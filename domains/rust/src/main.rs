use dimensional_unification_domains::{
    cosmology_dark_bulk, criticality, landauer_bit, machine_learning, molecular_bio,
    neurophysiology, quantum_chemistry, quantum_horizon, turbulence_fluids, K_B,
};

fn main() {
    println!("=== Dimensional Unification — Granular Science Evaluators (Rust std) ===");

    let (_, trace, ticks) = neurophysiology::simulate_channel(false, &[-50.0, -62.0, -75.0, -62.0]);
    let (d_eff, d_era, d_tot, mult) = neurophysiology::ingress_leverage(2, 6, 8, 0.25);
    println!(
        "[Neurophysiology]  T=310.15K bit={:.3e}J  ATP/bit={:.1}x  spike_ticks={} trace={:?}  2->6 bits: mult={}x leverage={:.2}x (net={:.3e}J)",
        landauer_bit(neurophysiology::BODY_TEMP_K),
        neurophysiology::atp_to_landauer_ratio(),
        ticks,
        trace,
        mult,
        d_era / d_eff,
        d_tot
    );

    let (info, bl, rel) = molecular_bio::two_state_gibbs_fold(0.0, 1.2, 1.5);
    println!(
        "[MolecularBio]     proofread(q=0.01,r=3)={:.1e}  fold I={:.4} <= beta*L={:.4} (D={:.4})",
        molecular_bio::proofreading_error(0.01, 3),
        info,
        bl,
        rel
    );

    let re = 1e6;
    println!(
        "[TurbulenceFluids] Re=1e6  K41 axis={:.1e}  vol(Re^9/4)={:.2e}  bits={:.1}  subgrid_drop(half)={:.3e}J",
        turbulence_fluids::k41_cells_per_axis(re),
        turbulence_fluids::k41_dof_3d(re),
        turbulence_fluids::k41_bits_needed(re),
        turbulence_fluids::subgrid_heat_floor(300.0, 45, 22)
    );

    let (k_min, _) = quantum_chemistry::sweep_goldilocks_curve(quantum_chemistry::STD_TEMP_K, 6, 0.3, 12);
    println!(
        "[QuantumChemistry] T=298.15K Landauer={:.3} kJ/mol  Goldilocks unique min k={} (m=6)",
        quantum_chemistry::landauer_kj_per_mol(quantum_chemistry::STD_TEMP_K),
        k_min
    );

    println!(
        "[MachineLearning]  direct 1-bit x0->(x0^x1) exists={}  2-bit latent ΔH={:.1e}  unique_min(m=2)={}",
        machine_learning::direct_1bit_translator_exists(),
        machine_learning::latent_2bit_roundtrip_entropy_delta([0.1, 0.25, 0.15, 0.5]),
        machine_learning::finite_latent_is_unique_min(300.0, 2, 0.2, 8)
    );

    let stiff = criticality::count_stiff_modes(1.0, 0.5, 1e-4, 100);
    let s10 = criticality::tur_min_entropy_production(K_B, 0.1);
    let s100 = criticality::tur_min_entropy_production(K_B, 0.01);
    println!(
        "[Criticality]      FIM stiff={}/100 (hidden={})  TUR 10x-precision={:.0}x cost  2D-Ising ξ(δ=0.01)={:.0} nm",
        stiff,
        100 - stiff,
        s100 / s10,
        criticality::ising_2d_corr_length_nm(1.0, 0.01)
    );

    let inv_s2 = 1.0 / 2.0_f64.sqrt();
    let (pg, pb, pa, _) = quantum_horizon::stinespring_cnot_dephasing((inv_s2, 0.0), (inv_s2, 0.0));
    println!(
        "[QuantumHorizon]   CNOT global_purity=1.0  local_purity {:.1}->{:.1}  ΔA/bit={:.3e} m² (4 ln2 ℓ_P²)",
        pb,
        pa,
        quantum_horizon::horizon_area_per_bits_m2(1)
    );
    let _ = pg;

    let (i0, i_mid, locked_mid, i_flat) = cosmology_dark_bulk::fold_crumple_relaxation_arch(1.5, 2.0);
    println!(
        "[DarkBulk/Arch]    R_GL(Ω_DM/Ω_b=5.36)={:.2}  arch I: {:.1} -> {:.3} (L={:.3}) -> {:.1}",
        cosmology_dark_bulk::gravitational_luminous_ratio(1.0, 5.36),
        i0,
        i_mid,
        locked_mid,
        i_flat
    );
}
