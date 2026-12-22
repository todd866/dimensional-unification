//! Criticality, sloppy-model compression, and TUR evaluator mirroring `Domains.Criticality`.

/// Counts how many eigenvalues in a geometric Fisher spectrum `λ0 * r^j` exceed noise floor `eps`.
pub fn count_stiff_modes(lambda0: f64, ratio: f64, eps: f64, total_dims: usize) -> usize {
    assert!(lambda0 > 0.0 && 0.0 < ratio && ratio < 1.0 && eps > 0.0);
    (0..total_dims)
        .filter(|&j| lambda0 * ratio.powi(j as i32) >= eps)
        .count()
}

/// Minimum steady-state entropy production rate from the Thermodynamic Uncertainty Relation:
/// `σ_min = 2 k_B / rel_error^2`, where `rel_error = sqrt(varJ) / J`.
pub fn tur_min_entropy_production(k_b: f64, rel_error: f64) -> f64 {
    assert!(k_b > 0.0 && rel_error > 0.0);
    2.0 * k_b / (rel_error * rel_error)
}

/// Exact 2D Ising correlation length (`ν = 1`): `ξ(δ) = ξ0 / δ`.
pub fn ising_2d_corr_length_nm(xi0_nm: f64, reduced_temp: f64) -> f64 {
    assert!(xi0_nm > 0.0 && reduced_temp > 0.0);
    xi0_nm / reduced_temp
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sloppy_fim_hides_majority_of_interior_modes() {
        let stiff = count_stiff_modes(1.0, 0.5, 1e-4, 100);
        assert_eq!(stiff, 14);
        let sloppy = 100 - stiff;
        assert_eq!(sloppy, 86);
    }

    #[test]
    fn tur_precision_costs_quadratically() {
        let s1 = tur_min_entropy_production(crate::K_B, 0.1);
        let s2 = tur_min_entropy_production(crate::K_B, 0.01);
        assert!(s1 > 0.0);
        // 10x sharper precision requires 100x higher entropy production floor
        assert!(((s2 / s1) - 100.0).abs() < 1e-10);
    }

    #[test]
    fn ising_2d_correlation_diverges_toward_tc() {
        let xi_far = ising_2d_corr_length_nm(1.0, 0.1);
        let xi_near = ising_2d_corr_length_nm(1.0, 0.01);
        assert_eq!(xi_far, 10.0);
        assert_eq!(xi_near, 100.0);
        assert!(xi_near > xi_far);
    }
}
