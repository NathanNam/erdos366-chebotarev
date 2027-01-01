import SK255Closed
import SK255Eval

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


set_option maxHeartbeats 850000
open PowerPrice Erdos366.Hermite
variable {F S X : Type} [Field F] [Algebra ℚ F] {ι : S → Type}
  [Fintype S] [∀ i, Fintype (ι i)] {L : PriceModel} [Algebra ℚ L.K]
local notation "ν₀" => Var X ι

/-- The Hermite formula in the function algebra evaluates to the
pointwise one. Every entry of the quadratic matrix is constant in x. -/
theorem signalLeg255 (M : Leg L X) (hM : M.Closed)
    (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (B : ℕ) (y : S → X → L.K) (Z : Matrix S S L.K) (k : S →₀ ℕ)
    (hy : ∀ i, y i ∈ M.space) (hz : ∀ i j, L.av (Z i j) ≤ 1) :
    (fun x => hermiteR B (fun i => y i x) Z k) ∈ M.space := by
  let W : Matrix S S (X → L.K) := Matrix.of fun i j _ => Z i j
  have hn := hermiteClosed255 M hM hq B y W k hy (fun i j => M.const_mem _ (hz i j))
  have eq : (fun x => hermiteR B (fun i => y i x) Z k) = hermiteR B y W k := by
    funext x
    let f : (X → L.K) →+* L.K := Pi.evalRingHom (fun _ : X => L.K) x
    have he := hermiteR_map f B y W k
    have hw : W.map f = Z := Matrix.ext (fun i j => rfl)
    have hyx : f ∘ y = (fun i => y i x) := rfl
    rw [hw,hyx] at he
    exact he.symm
  rw [eq]
  exact hn

theorem wireLeg255 (M : Leg L X) (hM : M.Closed)
    (hq : ∀ q : ℚ, L.av (algebraMap ℚ L.K q) ≤ 1)
    (R : Rig F X ι) (B : ℕ) (Z : Matrix S S (MvPolynomial ν₀ F))
    (τ : F →+* L.K) (z : Option ν₀ → L.K)
    (hy : ∀ i, R.signal τ (sig (z ∘ some)) i ∈ M.space)
    (hz : ∀ i j, L.av (((1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some))) i j) ≤ 1)
    (hm : ∀ i k, L.av (PowerPrice.mark (z ∘ some) i k) ≤ 1)
    (k : S → Fin (Nat.card X)) :
    (fun x => MvPolynomial.eval₂Hom τ z (wire250 R B Z x k)) ∈ M.space := by
  simp_rw [wireMap255]
  have hp : L.av (∏ i, PowerPrice.mark (z ∘ some) i (k i)) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => L.av.nonneg _) (fun i _ => hm i (k i))
  let Y := R.signal τ (sig (z ∘ some))
  let V := (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some))
  have hv := signalLeg255 M hM hq B Y V (index250 (X:=X) k) hy hz
  exact hM.mul_mem (M.const_mem _ hp) hv

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signalLeg255
#print axioms Erdos366.Skeleton.Neutral.wireLeg255
