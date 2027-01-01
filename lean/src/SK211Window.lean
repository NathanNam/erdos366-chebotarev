import SK172Win
import SK202LocalTap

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


open OAI.NumberTheory.Beal.Profile
open Erdos366.Action Erdos366.First Erdos366.Gate

/-- Dilating a lid multiplies its slope by exactly the dilation
factor, preserving both endpoints and the zero floor. -/
theorem lidScale211 (D : Band) {κ : ℝ} (hk : 0 < κ) (a c : ℝ) :
    (D.scale κ hk).lid 0 a (κ*c) = (fun t => 0 + D.lid 0 a c (t/κ)) := by
  funext t
  rw [zero_add]
  by_cases ht : t/κ ∈ D
  · rw [Band.lid_of_mem _ _ _ _ ((D.mem_scale κ hk).mpr ht),
      D.lid_of_mem _ _ _ ht,div_div_eq_mul_div,mul_comm c κ]
  · rw [Band.lid_of_notMem _ _ _ _ (mt (D.mem_scale κ hk).mp ht),
      D.lid_of_notMem _ _ _ ht]

variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
  {X : Type} [Finite X] {A : Env X}

/-- Lift the first arithmetic layer on the high band to the actual
conjugate of an integral observation. The same residue identification
works at once for every assignment of the finite alphabet. -/
theorem windowHigh211 (x : X → 𝓞 E) (hx : A.Typed I x) (σ : Gal(E/ℚ))
    (D : Band) {a : ℝ} {q N r s : ℕ} (hκ : 0 < κ)
    (hn : 1 ≤ N) (hr : N ≤ r) (hs : r < s)
    (hadm : Erdos366.Sep.Admissible D (Erdos366.Rho.top v.resPrime N r s)
      (D.lid 0 a ((q : ℝ) * Real.log v.resPrime.val)))
    {W : World Z.series} {u : W.Val (fun _ => X)}
    (ha : W.Assigns (fun _ => A) u)
    (hp : W.Has (Erdos366.Rho.arithmetic Z I (Erdos366.SplitDigits.incl v) σ 0 1 r s
      (D.lid 0 a ((q : ℝ) * Real.log v.resPrime.val)))
      (fun j ω => modO (v.resPrime.val^r) (x (u j ω)))) :
    Z.RealizesProfile W (.full I)
      ((D.scale κ hκ).lid 0 a (κ * q * Real.log v.resPrime.val))
      (fun j ω => σ • x (u j ω)) := by
  let f := RingOfIntegers.mapRingHom σ.toRingHom
  have tx (i : Z.ι) : A.Typed I (fun z => modO (v.resPrime.val^r) (x z)) :=
    fun _ _ he => congrArg _ (hx he)
  have ty (i : Z.ι) : A.Typed I (fun z => Z.glob i (f (x z))) :=
    fun _ _ he => congrArg _ (congrArg f (hx he))
  have tf (i : Z.ι) : A.Typed I (fun z => f (x z)) :=
    fun _ _ he => congrArg f (hx he)
  refine ⟨ha.typed (.of_forall tf),ha.zero.map (fun _ z => f (x z)),?_⟩
  rw [ScaledModel.view_full,mul_assoc κ,lidScale211]
  let G := branchOf (v := v) (Erdos366.SplitDigits.incl v) σ
  obtain ⟨φ,hφ⟩ := (theorem_6_8.{0,0} Z).label G r
  refine ((theorem_6_8.{0,0} Z).first I (Erdos366.SplitDigits.incl v) σ 0
    φ hφ hκ hn hr hs D.isBand hadm W _ ?_ _ ?_ ?_).mp hp
  · rw [up_zero]
    exact World.has_tap.mpr ⟨ha.typed (.of_forall tx),
      ha.zero.map (fun _ z => modO (v.resPrime.val^r) (x z))⟩
  · rw [up_zero]
    exact World.has_tap.mpr ⟨ha.typed (.of_forall ty),ha.zero.map (fun i z => Z.glob i (f (x z)))⟩
  · have hj := eventually_all.mpr (fun z : X => label_event hφ (x z))
    filter_upwards [hj] with i hi
    intro t
    rw [hi (u i t)]
    exact congrArg _ (Erdos366.SplitDigits.actual Z σ (x (u i t)) i).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lidScale211
#print axioms Erdos366.Skeleton.Neutral.windowHigh211
