use crate::aes::AES_BLOCK_LEN_BYTES;

/// The maximum amount of bytes we choose to allow in a chunk in the stream
pub const CHUNK_SIZE: usize = 65536;

/// The number of AES blocks in one stream chunk
pub const CHUNK_SIZE_BLOCKS: usize = CHUNK_SIZE / AES_BLOCK_LEN_BYTES;

