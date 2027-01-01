import SK777End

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


open Set Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

def change778 (f : ℝ → ℝ) (w a b : ℝ) := f w - f (w+a) - f (w+b) + f (w+a+b)

theorem convex778 (f g h : ℝ → ℝ) (hc : ContinuousOn f (Ici 0))
    (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (h x) x)
    (hp : ∀ x, 0 < x → 0 ≤ h x)
    {w a b : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ change778 f w a b := by
  have hm : MonotoneOn g (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (f':=h)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => hp x (interior_subset hx)
  have hn : MonotoneOn (fun x => f (x+a) - f x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f':=fun x => g (x+a) - g x)
      ((hc.comp (continuousOn_id.add continuousOn_const)
        (fun x hx => add_nonneg (mem_Ici.mp hx) ha)).sub hc) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      have hd : HasDerivAt (fun z => f (z+a)) (g (x+a)) x := by
        simpa only [Function.comp_def,mul_one] using
          (hf (x+a) (add_pos_of_pos_of_nonneg hx' ha)).comp x ((hasDerivAt_id' x).add_const a)
      exact (hd.sub (hf x hx')).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact sub_nonneg.mpr (hm hx (add_pos_of_pos_of_nonneg (mem_Ioi.mp hx) ha)
        (le_add_of_nonneg_right ha))
  have hu : f (w+a) - f w ≤ f (w+b+a) - f (w+b) :=
    hn hw (add_nonneg hw hb) (le_add_of_nonneg_right hb)
  rw [add_right_comm w b a] at hu
  unfold change778
  linarith only [hu]

variable {t u a b w : ℝ}

theorem positive778 (ht : 0 < t) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ change778 (loss777 t) w a b :=
  convex778 (loss777 t) (grad777 t) (fun x => 1/(x*(x+t)^2)) (continuous777 ht) (fun _ hx => first777 ht hx)
    (fun _ hx => second777 ht hx) (fun x hx => by positivity) hw ha hb

theorem compare778 (ht : 0 < t) (hu : t ≤ u) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    change778 (loss777 u) w a b ≤ change778 (loss777 t) w a b := by
  have hu' := ht.trans_le hu
  have h := convex778 (fun x => loss777 t x - loss777 u x)
    (fun x => grad777 t x - grad777 u x)
    (fun x => 1/(x*(x+t)^2) - 1/(x*(x+u)^2))
    ((continuous777 ht).sub (continuous777 hu'))
    (fun x hx => (first777 ht hx).sub (first777 hu' hx))
    (fun x hx => (second777 ht hx).sub (second777 hu' hx))
    (fun x hx => sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl hu) 2) hx.le))) hw ha hb
  unfold change778 at h ⊢
  linarith only [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.change778
#print axioms Erdos366.Skeleton.Neutral.convex778
#print axioms Erdos366.Skeleton.Neutral.positive778
#print axioms Erdos366.Skeleton.Neutral.compare778
