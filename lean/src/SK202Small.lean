import SK202Mass
import SK183BandAway

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

theorem cooling202 (D : Mesh) {ρ K : ℝ} (hρ : 1 < ρ) (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ p : Nat.Primes,
      (∃ m, ShortRows.resonant D (ρ^j) ρ p m) → damp202 K p ∈ Set.Icc (0:ℝ) 1 := by
  have hl : Tendsto (fun x : ℝ => K * (Real.log x / x)) atTop (𝓝 0) := by
    simpa only [id_eq,mul_zero] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul K
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hl.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_ge_atTop (u * D.z D.N)))
  refine ⟨N,fun j hj p hp => ⟨nonneg202 hK p,hu p.val ?_⟩⟩
  obtain ⟨i,hi⟩ := hp
  apply le_trans _ (resonantOuter183 D hi).1
  exact (le_div_iff₀ (bandPos183 D le_rfl)).mpr ((hN j hj).trans
    (le_mul_of_one_le_left (pow_pos (zero_lt_one.trans hρ) j).le hρ.le))

theorem extraBand202 (ρ : ℝ) (v : FinPlace E)
    (hv : v ∈ extra201 d b a k ρ) :
    ∃ z i q, ShortRows.resonant d.mesh (ρ^(k z i)) ρ v.resPrime q := by
  obtain ⟨p,hp,hv'⟩ := Finset.mem_biUnion.mp (subset202 d b a k ρ hv)
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv'
  have he : u.val.resPrime = p := Subtype.ext u.property
  rw [he]
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
  refine ⟨z,i,?_⟩
  simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cooling202
#print axioms Erdos366.Skeleton.Neutral.extraBand202
