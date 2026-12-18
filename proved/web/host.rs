// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What main.rs takes from the system, given by run.mjs. Nothing here is translated or proved.
//! SAFETY: the imports touch only the bytes that they are handed.
use std::io::Result;

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    /// A file's size, negative if there is none.
    fn find(path: *const u8, n: usize) -> i64;
    fn fetch(path: *const u8, n: usize, from: u64, to: *mut u8, size: usize);
    #[link_name = "write"]
    fn put(path: *const u8, n: usize, from: *const u8, size: usize);
    fn end(code: i32, said: *const u8, n: usize) -> !;
}

pub static SAID: std::sync::Mutex<String> = std::sync::Mutex::new(String::new());

pub fn exit(code: i32) -> ! {
    last("", code)
}

pub fn last(line: &str, code: i32) -> ! {
    let said = SAID.lock().unwrap().clone() + line;
    unsafe { end(code, said.as_ptr(), said.trim_end().len()) }
}

pub fn size(path: &str) -> Option<u64> {
    unsafe { find(path.as_ptr(), path.len()) }.try_into().ok()
}

pub fn read(path: &str, from: u64, to: &mut [u8]) -> Result<()> {
    Ok(unsafe { fetch(path.as_ptr(), path.len(), from, to.as_mut_ptr(), to.len()) })
}

pub fn write(path: &str, bytes: &[u8]) -> Result<()> {
    Ok(unsafe { put(path.as_ptr(), path.len(), bytes.as_ptr(), bytes.len()) })
}

/// They come as the file without a name.
pub fn args() -> Vec<String> {
    let mut all = vec![0; size("").unwrap() as usize];
    read("", 0, &mut all).unwrap();
    String::from_utf8(all).unwrap().split('\0').map(String::from).collect()
}

macro_rules! println { ($($t:tt)*) => {{ let line = format!($($t)*); crate::host::SAID.lock().unwrap().extend([&line, "\n"]) }} }
