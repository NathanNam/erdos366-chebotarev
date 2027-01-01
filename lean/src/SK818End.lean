import SK817End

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


open Finset Real
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000

variable {C : Type} [DecidableEq C] (τ : C → C)

def kernel818 (c : C) (a : ℝ) (d : C) (b : ℝ) :=
  if c = d then -(|b-a| * log |b-a|)
  else if c = τ d then |(-b)-a| * log |(-b)-a| else 0

theorem formula818 (c : C) (a : ℝ × ℝ) (e : C) (b : ℝ × ℝ) :
    mixed817 (kernel818 τ) c a e b =
      if c = e then rawBetween a b
      else if c = τ e then rawBetween a (-b.2,-b.1) else 0 := by
  unfold mixed817 kernel818 rawBetween
  by_cases h : c = e
  · simp only [ite_eq_left h]
    ring
  simp only [ite_eq_right h]
  split <;> ring

theorem same818 (c : C) (a : ℝ × ℝ) :
    mixed817 (kernel818 τ) c a c a = rawBetween a a := by
  rw [formula818,ite_eq_left rfl]

variable (p : Plan d G)
local notation "Z₀" => L × Gal(E/ℚ) × Band

omit [IsGalois ℚ E] in
theorem width818 (z : Z₀) : (reciprocal d p z).1 ≤ (reciprocal d p z).2 := by
  let B := expanded d z.1 z.2.2 p.κ₀ p.pos G
  exact (div_lt_div_of_pos_left p.pos B.pos B.lt).le

theorem raw818 (U V : Labels E L)
    (he : ∀ F, tally817 U (fun z : Z₀ => z.2.1) (reciprocal d p) F =
      tally817 V (fun z : Z₀ => z.2.1) (reciprocal d p) F)
    (φ : E →+* ℂ) :
    rawAt d p U φ = rawAt d p V φ := by
  have h := fee817 U _ (reciprocal d p) V _ (reciprocal d p) he
    (kernel818 (partner φ)) (same818 _) (fun i _ => width818 d p i) (fun i _ => width818 d p i)
  simp only [formula818] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.kernel818
#print axioms Erdos366.Skeleton.Neutral.formula818
#print axioms Erdos366.Skeleton.Neutral.same818
#print axioms Erdos366.Skeleton.Neutral.width818
#print axioms Erdos366.Skeleton.Neutral.raw818
