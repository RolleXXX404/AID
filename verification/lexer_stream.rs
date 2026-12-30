// Verification only. Compiled in the library crate's scope so the real
// private Lexer can be tested without exposing it through the public API.
fn main() -> std::io::Result<()> {
    use std::io::{self, BufRead, Read, Write};
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut header = String::new();
    let mut bytes = Vec::new();
    let mut index = 0;
    while input.read_line(&mut header)? != 0 {
        let size = header
            .trim_end()
            .parse::<usize>()
            .map_err(|_| io::ErrorKind::InvalidData)?;
        header.clear();
        bytes.resize(size, 0);
        input.read_exact(&mut bytes)?;
        let text = std::str::from_utf8(&bytes).map_err(|_| io::ErrorKind::InvalidData)?;
        let mut scanner = lexer::Lexer::new(text);
        loop {
            match scanner.next_token() {
                Ok(token) => {
                    writeln!(
                        output,
                        "{index} T {} {} {} {}",
                        token.line,
                        token.column,
                        token.end_column(),
                        token.text
                    )?;
                    if token.text == "<eof>" {
                        break;
                    }
                }
                Err(error) => {
                    writeln!(
                        output,
                        "{index} {} {} {} {}",
                        error.code, error.line, error.column, error.end_column
                    )?;
                    break;
                }
            }
        }
        index += 1;
    }
    output.flush()
}
