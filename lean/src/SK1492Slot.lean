import SK1492Goals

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

structure Slot1492 (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) where
  w : Win K A
  B : Band
  h : ℝ
  price : Option ℝ
  valid : match price with
    | none => w.cut.J = w.cut.I ∧ ∀ x, IsIntegral ℤ (arg1492 w x)
    | some c => ∀ (φ : K →+* ℂ) x, ‖φ (arg1492 w x)‖ ≤ Real.exp c

variable (r : Slot1492 K A)
def Slot1492.top (k : ℝ) :=
  match r.price with
  | none => r.h
  | some c => r.h + max (k*c / r.B.lo) (k*c / r.B.hi)

def Slot1492.cmd (k : ℝ) := Test.win r.w r.B (r.top k)

def Slot1492.mode := r.price.map (fun c (_ : InfinitePlace K) => c)

def Slot1492.slope (k : ℝ) (v : InfinitePlace K) :=
  match r.mode with
  | none => 0
  | some V => k * V v

theorem atZero1492 : r.top 0 = r.h := by
  unfold Slot1492.top
  split <;> simp

theorem endpoint1492 (k : ℝ) (v : InfinitePlace K) (g : Factor)
    {z : ℝ} (hz : z ∈ r.B.scale (rev1492 g).val (rev1492 g).property) :
    g.val * r.top 0 + r.slope k v / z ≤ g.val * r.top k := by
  rw [atZero1492]
  have hx : z / (rev1492 g).val ∈ r.B := (Band.mem_scale ..).mp hz
  obtain ⟨hl,hu⟩ := Band.mem_iff.mp hx
  unfold Slot1492.slope Slot1492.mode Slot1492.top
  cases h : r.price with
  | none => simp
  | some c =>
    simp only [Option.map_some,mul_add,add_le_add_iff_left]
    have hdiv : k*c/z = g.val * (k*c / (z / (rev1492 g).val)) := by
      have hp := g.property.ne'
      simp only [rev1492,div_inv_eq_mul]
      field_simp
    rw [hdiv]
    apply mul_le_mul_of_nonneg_left _ g.property.le
    rcases le_total 0 (k*c) with h₁|h₁
    · exact (div_le_div_of_nonneg_left h₁ r.B.pos hl).trans (le_max_left _ _)
    · have hv := div_le_div_of_nonneg_left (neg_nonneg.mpr h₁)
        (r.B.pos.trans_le hl) hu.le
      rw [neg_div,neg_div,neg_le_neg_iff] at hv
      exact hv.trans (le_max_right _ _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Slot1492
#print axioms Erdos366.Skeleton.Neutral.Slot1492
#print axioms Erdos366.Skeleton.Neutral.Slot1492
#print axioms Erdos366.Skeleton.Neutral.Slot1492
#print axioms Erdos366.Skeleton.Neutral.Slot1492
#print axioms Erdos366.Skeleton.Neutral.atZero1492
#print axioms Erdos366.Skeleton.Neutral.endpoint1492
