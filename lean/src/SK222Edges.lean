import SK200Theta
import SK221Frames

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


open Erdos366.Skeleton.ShortRows Chebyshev

/-- Preserve the row label when testing persistence. A prime passing
to another cell is charged once for the cell which it leaves. -/
def edges222 (D : Mesh) (s ρ : ℝ) (m : ℕ) : Finset Nat.Primes :=
  (cellPrimes183 D s ρ m).filter (fun p => ¬ ShortRows.resonant D (ρ*s) ρ p m)

theorem exitMem222 (D : Mesh) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {p : Nat.Primes} {m : ℕ} (hm : ShortRows.resonant D s ρ p m)
    (hn : ¬ ShortRows.resonant D (ρ*s) ρ p m) : p ∈ edges222 D s ρ m := by
  have _ := mul_pos (zero_lt_one.trans hρ) hs
  exact Finset.mem_filter.mpr ⟨(memCell183 D s ρ m p).mpr hm,hn⟩

/-- The exiting primes lie strictly above the lower endpoint, even
when the original resonance includes a cell endpoint. -/
theorem edgeRange222 (D : Mesh) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {m : ℕ} (hm : m < D.N) (p : Nat.Primes) (hp : p ∈ edges222 D s ρ m) :
    (p.val:ℝ) ∈ Set.Ioc ((1/D.z (m+1))*s) ((ρ^2/D.z (m+1))*s) := by
  obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hp
  have he := (cellIcc183 D s ρ hm p).mp ht
  have ht' : s < ρ * s := lt_mul_of_one_lt_left hs hρ
  rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,pow_two,mul_assoc]
  refine ⟨(div_lt_div_of_pos_right ht' (bandPos183 D hm)).trans_le he.1,?_⟩
  by_contra! hl
  apply hn
  apply (memCell183 D (ρ*s) ρ m p).mp
  apply (cellIcc183 D (ρ*s) ρ hm p).mpr
  exact ⟨hl.le,he.2.trans (div_le_div_of_nonneg_right ht'.le (bandPos183 D hm.le).le)⟩

theorem thetaIoc222 (T : Finset Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : ∀ p ∈ T, (p.val:ℝ) ∈ Set.Ioc a b) :
    (∑ p ∈ T, Real.log p.val) ≤ θ b - θ a := by
  let A := (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime
  let B := (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime
  have hs : A ⊆ B := by
    intro p hp
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,
      (Finset.mem_Ioc.mp h).2.trans (Nat.floor_mono hab)⟩,hp⟩
  let f : Nat.Primes → ℕ := fun p => p.val
  have he : (∑ p ∈ T, Real.log p.val) = ∑ p ∈ T.image f, Real.log ((p : ℕ) : ℝ) := by
    rw [Finset.sum_image (show Set.InjOn f T from fun _ _ _ _ h => Subtype.ext h)]
  change _ ≤ (∑ p ∈ B, Real.log (p:ℝ)) - ∑ p ∈ A, Real.log (p:ℝ)
  rw [he,← Finset.sum_sdiff_eq_sub hs]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hv := hT q hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨q.property.pos,
      (Nat.le_floor_iff (ha.trans hab)).mpr hv.2⟩,q.property⟩,?_⟩
    intro hh
    exact hv.1.not_ge ((Nat.le_floor_iff ha).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).2)
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edges222
#print axioms Erdos366.Skeleton.Neutral.exitMem222
#print axioms Erdos366.Skeleton.Neutral.edgeRange222
#print axioms Erdos366.Skeleton.Neutral.thetaIoc222
