//! Stand-in for rustc-hash: upstream scoring.rs only needs `FxHashMap`.
pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
