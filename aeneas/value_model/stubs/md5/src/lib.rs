//! Stand-in for md5: upstream weights.rs uses it only to perturb weights
//! (`sigma > 0`), which the differential test never does.
pub fn compute<T: AsRef<[u8]>>(_data: T) -> [u8; 16] {
    unreachable!("weight perturbation is not exercised")
}
