import SK182Prec
import SK182FlagBasis
import SK182ListData
import AM21End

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading OAI.NumberTheory.Beal.Jets
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B) (t : Option S → ℝ) (U : ℝ)

/-- Integral source formula with the actual floor, outer sector, flags
and full traversal. The source theorem already uses the scaled model. -/
def integral182 (a : Erdos366.Skeleton.Calibration.Plan d G) (l k : ℕ) (j : Places d a) (prec root : ℕ) : Prop :=
  letI : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  ∀ (u : ℕ) [NeZero u] (hn : exponent v.val.resPrime u = prec)
    (hs : v.val.resPrime.val ^ k ∣ u) (Z : ScaledModel v.val a.κ₀),
    SourceCost Z a.out (tileFamily178 d v.val.resPrime)
      (Erdos366.SplitDigits.incl v.val) (tileG182 d) (tileQ182 d)
      prec root (modulus b.pr l) (a.floor j.1) Finset.univ.toList
      ((G:ℝ)^250 - a.floor j.1) U (tilePos182 d b) (graphRows182 d b) B
      (offset182 d t) (separate182 d b v.val)
      (listData182 d b v.val (Erdos366.SplitDigits.incl v.val)) k
      (hn ▸ primary_dvd v.val.resPrime u) hs (dvd_refl (modulus b.pr l * u))
      ((assemble B R).val.map (modO (modulus b.pr l * u)))
      ((prism v.val.resPrime).const E) R

theorem paid182 (hp : p ∈ b.pr) (hi : high d b t U) {k : ℕ} {C : ℝ}
    (hc : U < C)
    (h : Joint (v := v.val) (tileFamily178 d v.val.resPrime) (tileG182 d) (tileQ182 d)
      U (tilePos182 d b) (graphRows182 d b) B (offset182 d t)
      (separate182 d b v.val) (identity182 (Erdos366.BlockFlag.Local v.val.resPrime E) B)
      R (listData182 d b v.val) k C)
    (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ g : ℕ in atTop, ∀ l : ℕ, l ≤ g^40 →
      ∃ (L : ℕ) (D : ℕ → ℕ), ∀ r ≥ L, ∀ s ≥ D r, ∀ j,
        integral182 d b p v B R t U (q g) l k j r s := by
  filter_upwards [above178 d b p v q hg hp C (hi.1.trans hc), growth d U q hg]
    with g hhi hgt
  intro l hl
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  apply common182
  intro j
  obtain ⟨L₀,hL,hr⟩ := h ((g:ℝ)^250 - (q g).floor j.1)
    ((le_sub_iff_add_le).2 (by rw [add_comm]; exact (hgt.2 j.1).le))
  refine ⟨L₀,hL,fun r h₁ => ?_⟩
  obtain ⟨D,hD,hs⟩ := hr r h₁
  refine ⟨D,hD,fun s h₂ u _ h₃ h₄ Z => ?_⟩
  have read := hs s h₂ (Erdos366.SplitDigits.incl v.val) Z (q g).out (q g).pos
    ((q g).floor j.1) Finset.univ.toList (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))
    k le_rfl (modulus b.pr l) u h₃ h₄
  exact read.2.2.2 (hhi l hl j.1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral182
#print axioms Erdos366.Skeleton.Neutral.paid182
