import Domains.Neurophysiology
import Domains.MolecularBio
import Domains.TurbulenceFluids
import Domains.QuantumChemistry
import Domains.MachineLearning
import Domains.Criticality

/-!
# Granular Domain Bridges — Foundation Audit

Collects all six domain bridge modules (`Neurophysiology`, `MolecularBio`, `TurbulenceFluids`,
`QuantumChemistry`, `MachineLearning`, `Criticality`) and audits every headline theorem with
`#print axioms`.
-/

#print axioms Domains.Neurophysiology.sodium_channel_not_memoryless
#print axioms Domains.Neurophysiology.neural_bank_exponential_states
#print axioms Domains.Neurophysiology.subthreshold_hold_zero_spikes
#print axioms Domains.Neurophysiology.action_potential_cycle_ticks_and_heat
#print axioms Domains.Neurophysiology.cortical_ingress_gain
#print axioms Domains.MolecularBio.proofreading_error_geometric_decay
#print axioms Domains.MolecularBio.proofreading_steps_bounded_by_atp
#print axioms Domains.MolecularBio.membrane_fold_locked_energy_bound
#print axioms Domains.TurbulenceFluids.k41_dof_exponent_eq_nine_fourths
#print axioms Domains.TurbulenceFluids.k41_dof_strictMono_reynolds
#print axioms Domains.TurbulenceFluids.subgrid_compression_heat_floor
#print axioms Domains.QuantumChemistry.goldilocks_unimodal_turnover
#print axioms Domains.QuantumChemistry.reversible_coherence_zero_erasure
#print axioms Domains.MachineLearning.latent_translator_goldilocks_and_budget
#print axioms Domains.MachineLearning.parity_modality_mismatch_witness
#print axioms Domains.Criticality.sloppy_fim_eigenvalue_compression
#print axioms Domains.Criticality.tur_precision_requires_dissipation
#print axioms Domains.Criticality.critical_correlation_divergence
