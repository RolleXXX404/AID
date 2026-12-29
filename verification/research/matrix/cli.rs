//! Standalone reference compiler for the optional matrix experiment.
use std::io::{self, Read};
use std::process::ExitCode;

fn main() -> ExitCode {
    let path = std::env::args().nth(1).unwrap_or_else(|| "-".into());
    let mut text = String::new();
    let input = if path == "-" {
        Ok(Box::new(io::stdin()) as Box<dyn Read>)
    } else {
        std::fs::File::open(&path).map(|file| Box::new(file) as Box<dyn Read>)
    };
    if let Err(e) = input.and_then(|file| file.take(65_540).read_to_string(&mut text)) {
        eprintln!("{e}");
        return ExitCode::from(2);
    }
    match aidc::matrix_experiment::specification(&text) {
        Ok(formula) => {
            print!("{formula}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{}", err.json(&path));
            ExitCode::FAILURE
        }
    }
}
