import SK230Modular
import SK229Raise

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


open WindowPrice
variable {C : Type} [Fintype C] (r : Readings E C G) (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
/-- Prefixes supply the residue of every integral row through the prefix depth,
even when the observation is taken after both matrix multiplications. -/
theorem advice262 {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (a : Fin r.A) (b : Fin (batch G)) (m : C → 𝓞 E) {h : ℝ} (hh : h ≤ (G:ℝ)^250) :
    Read.tap (up h) (fun _ z => modO (modulus pr l) (signal r a b m z)) ≤
      (prefixes r pr l).read Z := by
  let : NeZero (modulus pr l) := ⟨(modulusPositive pr l).ne'⟩
  refine Read.le_iff.mpr fun W x hx => ?_
  rw [prefixes, seesGrid] at hx
  have hs : W.HasTapMod (.full r.out) ((G:ℝ)^250) (modulus pr l)
      (fun j w => signal r a b m (x j w)) := by
    refine World.hasTapMod_pointwise_sum (s := Finset.univ)
      (x := fun i j w => ∑ c, r.mix a i * (m c * r.value i b c (x j w))) ?_
    intro i _
    refine World.hasTapMod_pointwise_sum (s := Finset.univ)
      (x := fun c j w => r.mix a i * (m c * r.value i b c (x j w))) ?_
    intro c _
    exact ((((seesCell Z _ _).mp (hx.2 i b c)).2).mul_left (m c)).mul_left (r.mix a i)
  exact World.sees_tap.mpr ⟨hx.1, (hs.mono hh).at_mod hs.typed⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.advice262
