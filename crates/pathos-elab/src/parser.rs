//! The parser of one input, and reading files.

use rustc_hash::FxHashMap as HashMap;
use std::rc::Rc;

use pathos_syntax::{Error, Lexer, Result, latin1, textmode};
use pathos_term::Term;

use crate::snapshot;
use crate::state::State;

/// A parser over one input. It builds terms and runs commands on the state
/// as it reads: there is no syntax tree in between.
pub struct Parser<'a> {
    pub(crate) lex: Lexer,
    pub(crate) st: &'a mut State,
    /// Reading a signature (`.eo`): `Type` is a token, `:` is a symbol
    /// character (for `eo::add` and the like), and literals are not
    /// normalized.
    pub(crate) is_signature: bool,
    /// Reading an SMT-LIB reference file: `let` is a token, unless
    /// `--no-parse-let`.
    pub(crate) is_reference: bool,
    /// An `exit` command was read.
    pub(crate) finished: bool,
    /// The number of terms bound by the `let`s whose body is being read
    /// (`d_letTerms` in Ethos): only in reference files, the only inputs
    /// in which `let` is lexed.
    pub(crate) let_terms: usize,
    /// For each variable, the number of those terms it is free in. A
    /// binder of one of these variables is an error
    /// (`Parser::ensure_no_let_capture`).
    pub(crate) let_free_var_count: HashMap<Term, usize>,
    /// The free variables of terms, computed while a `let` is in scope
    /// (`Parser::free_vars`).
    pub(crate) free_var_cache: HashMap<Term, Rc<[Term]>>,
    /// The macros that `define-fun` in this reference file defined, with
    /// `--reference-define-fun=macro`, and their names (`d_refMacros`):
    /// their applications are checked for capture
    /// (`Parser::ensure_valid_macro_app`).
    pub(crate) ref_macros: HashMap<Term, String>,
}

impl<'a> Parser<'a> {
    pub fn new(
        st: &'a mut State,
        input: Vec<u8>,
        input_name: &str,
        is_signature: bool,
        is_reference: bool,
    ) -> Parser<'a> {
        // `let` is only lexed in reference files (never in proofs or
        // signatures), `Type` and the `eo::` symbols only in signatures
        let lex_let = is_reference && st.ck.opts.parse_let;
        let mut lex = Lexer::new(input, input_name, lex_let, is_signature, is_signature);
        if st.ck.opts.keep_all_chars {
            lex.set_keep_all_chars();
        }
        Parser {
            lex,
            st,
            is_signature,
            is_reference,
            finished: false,
            let_terms: 0,
            let_free_var_count: HashMap::default(),
            free_var_cache: HashMap::default(),
            ref_macros: HashMap::default(),
        }
    }

    /// A parser for a proof on standard input, which Ethos names `stream`.
    pub fn for_standard_input(st: &'a mut State, input: Vec<u8>) -> Parser<'a> {
        let mut p = Parser::new(st, input, "stream", false, false);
        p.lex.set_stream();
        p
    }

    /// Runs the commands of the input to its end.
    pub fn parse_all(&mut self) -> Result<()> {
        while self.parse_next_command()? {}
        Ok(())
    }
}

/// Reads a file as a signature, a proof or a reference, unless it has been
/// read before. `file` is relative to the file being read. This is the
/// include of a file named on the command line: a name that cannot be
/// included is the error `main.cpp` reports.
pub fn include_file(
    st: &mut State,
    file: &str,
    is_signature: bool,
    is_reference: bool,
    reference_nf: Option<Term>,
) -> Result<()> {
    if try_include_file(st, file, is_signature, is_reference, reference_nf)? {
        Ok(())
    } else {
        Err(Error::plain(format!("cannot include file {file}")))
    }
}

/// `State::includeFile`: as [`include_file`], but false, for the caller to
/// report, if the name is not a regular file's (see `path::resolve`).
pub(crate) fn try_include_file(
    st: &mut State,
    file: &str,
    is_signature: bool,
    is_reference: bool,
    reference_nf: Option<Term>,
) -> Result<bool> {
    let Ok(input_path) = st.resolve_include(file) else {
        return Ok(false);
    };
    if !st.mark_included(&input_path) {
        st.record_include(file, is_signature, None);
        return Ok(true);
    }
    // an ordinary include does not switch the reference's checks off
    if is_reference {
        st.has_reference = true;
        st.reference_nf = reference_nf;
    }
    // a snapshot of this file, if the run has one, stands in for reading it
    if reference_nf.is_none()
        && snapshot::use_for_include(st, &input_path, is_signature, is_reference)
    {
        return Ok(true);
    }
    let current_path = std::mem::replace(&mut st.input_file, input_path.clone());
    let handled = st.with_plugin(|p, st| {
        p.include_file(st, &input_path, is_signature, is_reference, reference_nf)
    });
    if handled == Some(true) {
        st.input_file = current_path;
        return Ok(true);
    }
    let input = read_file(&input_path)?;
    st.record_include(file, is_signature, Some(&input));
    let mut p = Parser::new(st, input, &input_path, is_signature, is_reference);
    p.parse_all()?;
    p.st.record_include_end();
    p.st.input_file = current_path;
    if p.st.assumption_level() != 0 {
        // reported through the lexer, like any other error in the file
        let open =
            p.st.innermost_scope_symbol()
                .unwrap_or_default()
                .to_string();
        return Err(p.lex.parse_error(format!(
            "This file did not preserve assumption scope. The most recent open assumption was \
             {open}."
        )));
    }
    st.with_plugin(|p, st| {
        p.finalize_include_file(st, &input_path, is_signature, is_reference, reference_nf)
    });
    st.take_plugin_error().map_or(Ok(true), Err)
}

/// The bytes of a file. Paths are byte strings held as described in
/// `pathos_syntax::latin1`.
pub(crate) fn read_file(path: &str) -> Result<Vec<u8>> {
    let os_path = latin1::to_os(path);
    match std::fs::read(&os_path) {
        Ok(bytes) => Ok(textmode::input(bytes)),
        Err(_) => Err(Error::fatal(format!("Couldn't open file: {path}"))),
    }
}
