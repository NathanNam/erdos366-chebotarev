import SK1466End
import SK859End
import SK875End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k)

open Erdos366.Noise
variable {N : ℕ} {X I : Type} [Fintype X]

theorem restrict1467 {p l : Fin k → ℝ}
    (hl : ∀ i j, l i < l j → p j < p i ∨ (p j = p i ∧ i < j))
    (j : Fin (min M k)) (a b : Fin (size1456 k M j))
    (h : l (flat1457 hk hM ⟨j,a⟩) < l (flat1457 hk hM ⟨j,b⟩)) :
    p (flat1457 hk hM ⟨j,b⟩) < p (flat1457 hk hM ⟨j,a⟩) ∨
      (p (flat1457 hk hM ⟨j,b⟩) = p (flat1457 hk hM ⟨j,a⟩) ∧ a < b) := by
  rcases hl _ _ h with he|⟨he,hj⟩
  · exact Or.inl he
  exact Or.inr ⟨he,Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left (Fin.lt_def.mp hj))⟩

include hk hM in
theorem prescribed1467 (hkN : k ≤ N) (e : Fin k → I) (f : X → ℂ) {Z : ℝ} (hz : 0 < Z)
    (l g : Fin k → ℝ) (hi : Function.Injective g)
    (hl : ∀ i j, l i < l j → s.p j < s.p i ∨ (s.p j = s.p i ∧ i < j))
    (hg : ∀ i j, g i < g j → s.q j < s.q i ∨ (s.q j = s.q i ∧ i < j)) :
    feasible918 e l g s.p s.q (fun x => s.x (f x))
      (interaction802 s + s.r/2 * slack1466 M N Z (rmean fun x => ‖f x‖^2)) := by
  let t := slice1457 hk hM s
  let R := fun j => interaction802 (t j) + (t j).r/2 *
    slope1458 (((N-1)/M : ℕ):ℝ) Z (rmean fun x => ‖f x‖^2)
  suffices h : feasible918 e l g s.p s.q (fun x => s.x (f x)) (∑ j, R j) by
    obtain ⟨b,be,bg,bL,bU,bl,bc⟩ := h
    exact ⟨b,be,bg,bL,bU,bl,bc.trans (sum1466 hk hM s N hz _)⟩
  refine sigma918 _ _ _ _ _ _ (blocks1457 hk hM) hi R ?_
  intro j
  exact tied1459 (t j) (fun i => e (flat1457 hk hM ⟨j,i⟩))
    (fun i => l (flat1457 hk hM ⟨j,i⟩)) (fun i => g (flat1457 hk hM ⟨j,i⟩))
    ((counts1456 hk hM hkN).1 j) (hi.comp (embed1464 hk hM j).injective)
    (restrict1467 hk hM hl j) (restrict1467 hk hM hg j) (real1456 hk hM hkN j).2 hz f

variable {D C : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]

def priced1467 (e : D → I) (p q : D → ℝ) (x : X → D → ℂ) (R : ℝ) : Prop :=
  ∃ l g : D → ℝ, Function.Injective l ∧ Function.Injective g ∧
    (∀ i j, p j < p i → l i < l j) ∧ (∀ i j, q j < q i → g i < g j) ∧
    feasible918 e l g p q x R

include hM in
theorem simultaneous1467 {b : C → ℕ} (σ : (Σ c, Fin (b c)) ≃ D)
    (t : ∀ c, Spacing.Data (b c)) (hk : ∀ c, 0 < b c) (hn : ∀ c, b c ≤ N)
    (p q : D → ℝ) (e : D → I) (f : C → X → ℂ) (x : X → D → ℂ)
    (hp : ∀ c i, p (σ ⟨c,i⟩) = (t c).p i) (hq : ∀ c i, q (σ ⟨c,i⟩) = (t c).q i)
    (hx : ∀ c a i, x a (σ ⟨c,i⟩) = (t c).x (f c a) i) {Z : ℝ} (hz : 0 < Z) :
    priced1467 e p q x (∑ c, (interaction802 (t c) +
        (t c).r/2 * slack1466 M N Z (rmean fun a => ‖f c a‖^2))) := by
  obtain ⟨l,li,lp,lt⟩ := keys1460 σ p
  obtain ⟨g,gi,gq,gt⟩ := keys1460 σ q
  refine ⟨l,g,li,gi,lp,gq,sigma918 e l g p q x σ gi _ fun c => ?_⟩
  simp only [hp,hq,hx]
  refine prescribed1467 (hk c) hM (t c) (hn c) _ (f c) hz _ _ ?_ ?_ ?_
  · intro i j he
    exact eq_of_heq (Sigma.mk.inj (σ.injective (gi he))).2
  · intro i j he
    simpa only [hp] using lt c i j he
  · intro i j he
    simpa only [hq] using gt c i j he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restrict1467
#print axioms Erdos366.Skeleton.Neutral.prescribed1467
#print axioms Erdos366.Skeleton.Neutral.priced1467
#print axioms Erdos366.Skeleton.Neutral.simultaneous1467
