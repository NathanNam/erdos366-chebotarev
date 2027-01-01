import SK1176End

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


open Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

def keys1177 : Bool → Type
  | true => Bool
  | false => Fin 3

instance slots1177 (d : Bool) : Fintype (keys1177 d) := by
  cases d
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype Bool)

def choose1177 {X : Type} (m : Bool → X) (r : Fin 3 → X) :
    (d : Bool) → keys1177 d → X
  | true => m
  | false => r


theorem left1177 (d : Bool) (h : d = true) :
    ∃ g : Bool ≃ keys1177 d, ∀ {X : Type} (m : Bool → X) (r : Fin 3 → X) i,
      choose1177 m r d (g i) = m i := by
  subst d
  exact ⟨Equiv.refl Bool,fun _ _ _ => rfl⟩

theorem right1177 (d : Bool) (h : d ≠ true) :
    ∃ g : Fin 3 ≃ keys1177 d, ∀ {X : Type} (m : Bool → X) (r : Fin 3 → X) i,
      choose1177 m r d (g i) = r i := by
  cases d
  · exact ⟨Equiv.refl (Fin 3),fun _ _ _ => rfl⟩
  · contradiction
open Erdos366.Noise Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 50000

variable {K F X A S : Type} [Field K] [Field F]
    (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (split : S → X ≃ A × letters996 P b)
    (e : K →+* F)
    (x : S → A → K) (v : S → X → letters996 P b)
    (t : (K →+* ℂ) → S → ℝ)

    (l : S → Bool) (c : S → K) (n : S → ℕ)
    (a : ∀ s, Fin (n s) → X → letters996 P b)
    (B : (K →+* ℂ) → S → ℝ)

def table1177 (s : S) (i : keys1177 (l s)) (u : X) : F :=
  choose1177 (fun j => coeff1158 P b w split (fun z => e ∘ x z) v s j u)
    (![e (c s * x s (split s u).1),e (c s) * (∑ j, word1135 P b w (a s j u)),
        word1135 P b w (v s u)] : Fin 3 → F) (l s) i

def radii1177 [Fintype A] (σ : K →+* ℂ) (s : S) :=
  choose1177 (rho1158 x t σ s) (rRate1176 (log ‖σ (c s)‖) (B σ s)) (l s)

variable (hc : ∀ s, IsIntegral ℤ (e (c s)))
    (hi : ∀ s j, l s = true → IsIntegral ℤ (e (x s j)))
    (hr : ∀ s j, l s ≠ true → IsIntegral ℤ (e (c s * x s j)))

include hw hc hi hr in
theorem integral1177 (s : S) (i : keys1177 (l s)) (u : X) :
    IsIntegral ℤ (table1177 P b w split e x v l c n a s i u) := by
  have hw' := phaseIntegral209 (torsion1145 P b w hw)
  unfold table1177
  by_cases h : l s = true
  · obtain ⟨g,hg⟩ := left1177 _ h
    obtain ⟨j,rfl⟩ := g.surjective i
    rw [hg]
    unfold coeff1158
    split
    · exact hw' _
    · exact (hi s _ h).add (hw' _)
  obtain ⟨g,hg⟩ := right1177 _ h
  obtain ⟨j,rfl⟩ := g.surjective i
  rw [hg]
  fin_cases j
  · exact hr s _ h
  · exact (hc s).mul (IsIntegral.sum _ (fun _ _ => hw' _))
  · exact hw' _

def rig1177 (env : Env X)
    (h : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (hd : ∀ s, IsIntegral ℤ (e (c s)))
    (hx : ∀ s j, l s = true → IsIntegral ℤ (e (x s j)))
    (hy : ∀ s j, l s ≠ true → IsIntegral ℤ (e (c s * x s j))) :
    Rig F X (fun s => keys1177 (l s)) where
  env := env
  tap := View.copy 0 id
  top := fun _ => 0
  tap_zero := by intro x y h; exact h rfl
  coeff := table1177 P b w split e x v l c n a
  integral := integral1177 P b w h split e x v l c n a hd hx hy


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.keys1177
#print axioms Erdos366.Skeleton.Neutral.choose1177
#print axioms Erdos366.Skeleton.Neutral.left1177
#print axioms Erdos366.Skeleton.Neutral.right1177
#print axioms Erdos366.Skeleton.Neutral.table1177
#print axioms Erdos366.Skeleton.Neutral.radii1177
#print axioms Erdos366.Skeleton.Neutral.integral1177
#print axioms Erdos366.Skeleton.Neutral.rig1177
