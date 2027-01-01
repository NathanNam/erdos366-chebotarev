import SK282End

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


open Gauss PowerPrice Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {D X L₀ A B : Type} {ι : D → Type} [Field A] [Field B]
  [Fintype D] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig A X ι) (path : ∀ s, ι s → Finset L₀)
local notation "ν" => Var X ι ⊕ L₀
set_option maxHeartbeats 7000000

/-- A fresh variable per term multiplied by a shared path of edge variables. -/
def word287 {C : Type} [CommMonoid C] (z : ν → C) (s : D) (i : ι s) : C :=
  z (.inl (.inl ⟨s,i⟩)) * ∏ j ∈ path s i, z (.inr j)

def lifted287 : Trial A ν X where
  env := R.env
  tap := R.tap
  S := D
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s k x := PowerPrice.mark (MvPolynomial.X ∘ Sum.inl) s k *
    R.signal MvPolynomial.C (word287 path MvPolynomial.X) s x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [PowerPrice.mark]⟩
  integral s k x := by
    apply mul_mem
    · unfold PowerPrice.mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun i _ =>
        mul_mem (mul_mem (intPoly_X _) (prod_mem fun j _ => intPoly_X _)) (intPoly_C (R.integral s i x))

theorem eval287 (σ : A →+* B) (z : ν → B) (s : D) (k : Fin (Nat.card X)) (x : X) :
    MvPolynomial.eval₂Hom σ z ((lifted287 R path).coeff s k x) =
      PowerPrice.mark (z ∘ Sum.inl) s k * R.signal σ (word287 path z) s x ^ k.val := by
  dsimp only [lifted287]
  rw [map_mul,map_pow]
  congr 1
  · unfold PowerPrice.mark
    split <;> simp
  simp [Rig.signal,word287]

def weight287 (w : ∀ s, ι s → ℝ) (u : L₀ → ℝ) (f : D → ℕ → ℝ) : ν → ℝ :=
  Sum.elim (PowerPrice.extend X (fun s i => w s i - ∑ j ∈ path s i, u j) f) u

variable [Finite L₀] {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
  (w : ∀ s, ι s → ℝ) (u : L₀ → ℝ)

def vars287 (a : Arena A B) (w : ∀ s, ι s → ℝ) (u : L₀ → ℝ) :=
  word287 path (a.x (weight287 (X:=X) path w u 0))

include ha in
omit [Nonempty X] [Finite X] in
theorem modulus287 (s : D) (i : ι s) :
    p.av (vars287 (X:=X) path a w u s i) = Real.exp (-w s i) := by
  simp only [vars287,word287,map_mul,map_prod,ha.av_x,weight287,PowerPrice.extend,
    Sum.elim_inl,Sum.elim_inr,← Real.exp_sum,← Real.exp_add,Finset.sum_neg_distrib]
  congr 1
  ring

include ha in
theorem charge287 {f : D → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    (lifted287 R path).price a p (weight287 (X:=X) path w u f) =
      R.charge p a.emb (vars287 (X:=X) path a w u) f := by
  unfold Trial.price Rig.charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body Rig.body
  change Body.view p.lab R.tap + (∑ s : D, _) = _
  congr 1
  refine sum_congr rfl fun s _ => congrArg (Leg.atSite · (up (R.top s))) ?_
  apply ((lifted287 R path).gen_leg ..).unique
  let z := a.x (weight287 (X:=X) path w u f)
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => PowerPrice.mark (z ∘ Sum.inl) s k •
          R.signal a.emb (vars287 (X:=X) path a w u) s ^ k.val)
      from funext fun k => funext fun x => eval287 R path a.emb z s k x]
  refine (Leg.gen_series_card _ _ (hf s)).rescale fun k => ?_
  rw [p.lab.av_scl]
  unfold PowerPrice.mark
  split
  · rename_i h
    rw [map_one,h,hf,neg_zero,Real.exp_zero]
  exact ha _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.word287
#print axioms Erdos366.Skeleton.Neutral.lifted287
#print axioms Erdos366.Skeleton.Neutral.eval287
#print axioms Erdos366.Skeleton.Neutral.weight287
#print axioms Erdos366.Skeleton.Neutral.vars287
#print axioms Erdos366.Skeleton.Neutral.modulus287
#print axioms Erdos366.Skeleton.Neutral.charge287
