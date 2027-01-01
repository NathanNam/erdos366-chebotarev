import SK1158Joint
import SK1109End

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


open Gauss Real Finset PowerPrice
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
variable {K B X J ν : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)]
    (R : Rig K X ι) (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    [Finite ν] (u : Var X ι → ν)
    (Q : Arena K B) (p : PriceAt B) (w : ν → ℝ) (f : J → ℕ → ℝ)

theorem card1159 (b : ℕ) (h : 0 < b) : b^2 = last999 b + 1 := by
  have hp : 0 < b^2 := pow_pos h 2
  rw [last999,← Nat.cast_pow, Nat.ceil_natCast]
  omega

theorem span1159 (L : PriceModel) {Y : Type} (z : Y → L.K) (g : ℕ → ℝ)
    (hg : g 0 = 0) {b : ℕ} (h : 0 < b) :
    (cut1086 L z (last999 b) g).Gen
      (fun k : Fin (b^2) => L.scl (g k.val) • z ^ k.val) := by
  rw [card1159 b h]
  exact generate1086 L z _ g hg

theorem auxLeg1159 (hq : Q.Generic p) (h₀ : ∀ i, f i 0 = 0)
    (hw : ∀ i k, w (u (.inr (i,k))) = f i k.val) (j : J) :
    (embed1105 (cut1158 R b hb hs) u).leg Q p w j =
    cut1086 p.lab (R.signal Q.emb (sig (Q.x w ∘ u)) j) (last999 b) (f j) := by
  let Y := R.signal Q.emb (sig (Q.x w ∘ u)) j
  have hm (k : Fin (b^2)) : p.av (PowerPrice.mark (Q.x w ∘ u) j (Fin.castLE hs k)) =
      p.lab.av (p.lab.scl (f j k.val)) := by
    rw [PriceModel.av_scl]
    unfold PowerPrice.mark
    split
    · rename_i h
      change k.val = 0 at h
      rw [map_one,h,h₀,neg_zero,exp_zero]
    · rw [Function.comp_apply,hq.av_x,hw]
      rfl
  have hg := (span1159 p.lab Y (f j) (h₀ j) hb).rescale hm
  apply ((embed1105 (cut1158 R b hb hs) u).gen_leg Q p w j).unique
  change (cut1086 p.lab Y (last999 b) (f j)).Gen (fun (k : Fin (b^2)) x =>
    Q.eval w (MvPolynomial.rename u ((cut1158 R b hb hs).coeff j k x)))
  simp only [Arena.eval,MvPolynomial.eval₂Hom_rename]
  change (cut1086 p.lab Y (last999 b) (f j)).Gen (fun (k : Fin (b^2)) x =>
    MvPolynomial.eval₂Hom Q.emb (Q.x w ∘ u) (R.trial.coeff j (Fin.castLE hs k) x))
  simp only [R.trial_eval]
  exact hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.card1159
#print axioms Erdos366.Skeleton.Neutral.span1159
#print axioms Erdos366.Skeleton.Neutral.auxLeg1159
