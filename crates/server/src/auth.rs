//! Passwords and tokens.

use argon2::Argon2;
use argon2::password_hash::phc::PasswordHash;
use argon2::password_hash::{PasswordHasher, PasswordVerifier};
use sha2::{Digest, Sha256};
use stemma_store::Hash;
use uuid::Uuid;

/// Argon2id with a random salt, and the parameters that the library recommends.
pub fn hash_password(password: &str) -> Result<String, String> {
    if password.chars().count() < 12 {
        return Err("a password needs at least 12 characters".into());
    }
    let hash: PasswordHash =
        Argon2::default().hash_password(password.as_bytes()).map_err(|e| e.to_string())?;
    Ok(hash.to_string())
}

/// Takes as long without an account as with one, so that nobody can find out
/// who has one.
pub fn right_password(password: &str, hash: Option<&str>) -> bool {
    const NOBODY: &str = "$argon2id$v=19$m=19456,t=2,p=1$c3RlbW1hIG5vYm9keQ$\
                          AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";
    let Ok(parsed) = PasswordHash::new(hash.unwrap_or(NOBODY)) else { return false };
    let right = Argon2::default().verify_password(password.as_bytes(), &parsed).is_ok();
    right && hash.is_some()
}

/// 244 random bits.
pub fn new_token() -> String {
    format!("{}{}", Uuid::new_v4().simple(), Uuid::new_v4().simple())
}

pub fn token_hash(token: &str) -> Hash {
    Sha256::digest(token.as_bytes()).into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn passwords() {
        assert!(hash_password("short").is_err());
        let hash = hash_password("correct horse battery").unwrap();
        assert!(hash.starts_with("$argon2id$"));
        assert_ne!(hash, hash_password("correct horse battery").unwrap());
        assert!(right_password("correct horse battery", Some(&hash)));
        assert!(!right_password("correct horse", Some(&hash)));
        assert!(!right_password("correct horse", None));
        assert!(!right_password("", Some("not a hash")));
    }

    /// Otherwise the time would give away who has an account.
    #[test]
    fn the_hash_for_nobody_is_as_much_work() {
        let start = std::time::Instant::now();
        assert!(!right_password("x", None));
        let nobody = start.elapsed();
        let hash = hash_password("correct horse battery").unwrap();
        let start = std::time::Instant::now();
        assert!(!right_password("x", Some(&hash)));
        assert!(nobody * 5 > start.elapsed(), "{nobody:?}");
        let parameters = |h: &str| h.split('$').take(4).map(String::from).collect::<Vec<_>>();
        assert!(hash.starts_with(&parameters("$argon2id$v=19$m=19456,t=2,p=1$").join("$")));
    }
}
