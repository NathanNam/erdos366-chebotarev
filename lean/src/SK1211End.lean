import SK1210End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World

open WindowPrice
variable {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y}
    (w : Win K A₀)

def tops1211 (J : Cut) (h off : ℝ) (j : ↥J.parts) : ℝ :=
  if j.val = J.J then h else off

def local1211 (j : ↥w.cut.parts) : Win K A₀ :=
  {w with cut := focus1204 w.cut.partition_parts j, typed := w.typed}

theorem target1211 (B : Band) (b c h off C : ℝ) (hc : |c| ≤ C)
    (he : off + 2*C/B.lo ≤ b) :
    band1210 (A₀:=fun _ => A₀) M w.cut.partition_parts B b c (tops1211 w.cut h off)
        (fun k z => M.glob k (w.x z)) = w.read M B (h-b) c := by
  let i : ↥w.cut.parts := ⟨w.cut.J,w.cut.mem_parts⟩
  let g (j : ↥w.cut.parts) := (local1211 w j).read M B (tops1211 w.cut h off j - b) c
  have main : g i = w.read M B (h-b) c := by
    unfold g tops1211
    rw [ite_eq_left (show i.val = w.cut.J from rfl)]
    rfl
  change univ.sup g = _
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (main.ge.trans (Finset.le_sup (mem_univ i)))
  by_cases hj : j.val = w.cut.J
  · exact (congrArg g (show j = i from Subtype.ext hj)).le.trans main.le
  have zero : g j = ⊥ := by
    unfold g tops1211
    rw [ite_eq_right hj]
    apply Win.read_bot
    intro r hr
    have hr' := B.mem_pos hr
    linarith only [below1201 B.pos he hc hr' (show B.lo ≤ 2*r by linarith [hr.1])]
  exact zero.le.trans bot_le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tops1211
#print axioms Erdos366.Skeleton.Neutral.local1211
#print axioms Erdos366.Skeleton.Neutral.target1211
