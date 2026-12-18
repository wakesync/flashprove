// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Files and output, on a machine or in WebAssembly.
pub use own::*;
use std::io::Read;

#[cfg(not(target_family = "wasm"))]
mod own {
    pub use std::process::exit;

    /// No core file, and no tracing by the account's other programs.
    pub fn shut() {
        // SAFETY: this is the C library's signature, and the call reads no memory.
        #[cfg(target_os = "linux")]
        unsafe extern "C" {
            fn prctl(what: i32, ...) -> i32;
        }
        #[cfg(target_os = "linux")]
        assert!(unsafe { prctl(4, 0usize) } == 0, "core files can't be turned off");
    }

    pub fn arguments() -> Vec<String> {
        std::env::args().skip(1).collect()
    }

    pub fn open(path: &str) -> Box<dyn std::io::Read + Send> {
        let file = || std::fs::File::open(path).unwrap_or_else(|why| panic!("cannot read {path}: {why}"));
        let odd = std::fs::metadata(path).is_ok_and(|x| !x.is_file());
        assert!(!odd || path == "/dev/null", "cannot read {path}: it is no plain file");
        Box::new(std::io::BufReader::with_capacity(1 << 16, file()))
    }

    pub fn say(line: String) {
        println!("{line}")
    }
}

#[cfg(target_family = "wasm")]
mod own {
    // SAFETY: road.mjs gives these. They read only the bytes that they are shown.
    #[link(wasm_import_module = "host")]
    unsafe extern "C" {
        /// Gives a file's size, or -1. Then fetch copies it. Without a name, the file has the arguments.
        safe fn find(name: *const u8, length: usize) -> isize;
        fn fetch(to: *mut u8);
        safe fn print(text: *const u8, length: usize);
        pub safe fn exit(code: i32) -> !;
    }

    pub fn shut() {}

    pub fn arguments() -> Vec<String> {
        super::text("").split_terminator('\0').map(String::from).collect()
    }

    pub fn open(path: &str) -> Box<dyn std::io::Read + Send> {
        let size =
            usize::try_from(find(path.as_ptr(), path.len())).unwrap_or_else(|_| panic!("cannot read {path}"));
        let mut bytes = Vec::with_capacity(size);
        // SAFETY: fetch writes the size that find gave, for which there is room.
        unsafe { (fetch(bytes.as_mut_ptr()), bytes.set_len(size)) };
        Box::new(std::io::Cursor::new(bytes))
    }

    pub fn say(line: String) {
        print(line.as_ptr(), line.len());
    }
}

pub fn start_of(path: &str, most: usize) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(most.min(1 << 23));
    let read = open(path).take(most as u64).read_to_end(&mut bytes);
    read.unwrap_or_else(|why| panic!("cannot read {path}: {why}"));
    bytes
}

/// A file of the caller's own.
fn file(path: &str) -> &'static [u8] {
    let bytes = start_of(path, 1 << 29);
    assert!(bytes.len() < 1 << 29, "{path} is too large");
    bytes.leak()
}

pub fn text(path: &str) -> &'static str {
    str::from_utf8(file(path)).unwrap_or_else(|_| panic!("{path} is not text"))
}
