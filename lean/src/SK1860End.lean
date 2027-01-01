import SK1859End
import SK1858End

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


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e)

open Erdos366.Paths
omit [IsGalois ℚ E]
variable (s : Signs G k)
  {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
variable (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : Frame G δ Unit tag I tree) (a : Fin G)

open Erdos366.RunFactors (Layout Sized)
variable {C V : ℝ} {c : L → ℝ} {n : ℕ} {P₀ : Supply1856 B}
  {t : Fin (lengthOf B) → ℝ} (j : Picks G)
variable (valid : ∀ b q, Safe1842 b q → Added1837 b q (F b q))

theorem layouts_at1860 (H : Conditions B t C V n tag tree c) (M : Rates1856 B P₀ t m)
    (K : Type) (d : Steps B (s a)) :
    Layout G C n tag tree c (prime B (s a) (P₀.p (s a)) (P₀.q (s a)) d)
      (lists B (s a) a (j a) t (fun _ : K => initial B s j a.val) d.val)
      (Erdos366.SingleRuns.translated B (s a) a (j a) t d) := by
  have pre := before_level B s j t H.one H.cap a.val a.isLt.le
  have lim := limits_from B s j a H.one H.cap pre K
  obtain ⟨x,pl⟩ := H.place
  exact layouts B (s a) a (j a) t _ pl lim H.one le_rfl H.pos H.small H.mass H.poly _
    (fun b => ((M a (s a)).1 (j a) b).2.1) d

include valid j in
theorem interior_size1860 (H : Conditions B t C V n tag tree c) (M : Rates1856 B P₀ t m)
    (init : Sized (Erdos366.Paths.heightAt V (clock B s a.val)) start)
    (r : ℕ) (hr : r ≤ count B (s a)+1) :
    Sized (Erdos366.Paths.heightAt V (clock B s a.val + r)) (inside1857 B s F m start a r) := by
  induction r with
  | zero => exact init
  | succ r ih =>
    let d : Steps B (s a) := ⟨r,hr⟩
    have old := ih (by omega)
    have act := actual1858 B s F m start a valid M (j a) d
    have unit := (M a (s a)).1 (j a) d
    have bound := one_more1859 H.v1 H.fixed (clock B s a.val+r)
      act.1 act.2 (unit.2.1.trans H.tall)
      (fun i σ => (unit.2.2 i σ).trans (Real.exp_le_exp.mpr H.tall)) old
    simpa only [Erdos366.Paths.heightAt,← Nat.add_assoc,Nat.cast_add,Nat.cast_one] using bound

include valid j in
theorem frames_size1860 (H : Conditions B t C V n tag tree c) (M : Rates1856 B P₀ t m)
    (init : Sized V start) (r : ℕ) (hr : r ≤ G) :
    Sized (Erdos366.Paths.heightAt V (clock B s r)) (frames1857 B s F m start r) := by
  induction r with
  | zero =>
    apply Erdos366.RunFactors.enlarge_size init
    simp only [Erdos366.Paths.heightAt,clock,Nat.cast_zero,zero_add,mul_one]
    linarith only [H.v1]
  | succ r ih =>
    let z : Fin G := ⟨r,hr⟩
    rw [show frames1857 B s F m start (r+1) = _ from boundary1857 B s F m start z,
        show clock B s (r+1) = _ from time_next B s z]
    exact interior_size1860 B s F m _ z j valid H M (ih (by omega)) _ le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layouts_at1860
#print axioms Erdos366.Skeleton.Neutral.interior_size1860
#print axioms Erdos366.Skeleton.Neutral.frames_size1860
