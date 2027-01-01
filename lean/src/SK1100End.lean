import SK1099End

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


open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (c : ∀ j, Body (L j).lab (X j))
set_option maxHeartbeats 3000000
set_option maxRecDepth 71000

variable {Λ : Type} [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (Q : Arena K B)
    (I : Λ → Sector) (N : Λ → ℕ) (F t : Λ → ℝ) (freq : ∀ a, ℕ → D a → ℝ)
    (P : Finset Nat.Primes) {J T : Ω → Type} [∀ j, Finite (J j)] [∀ j, Finite (T j)]
    (y : ∀ j, J j → ℝ) (f : ∀ j, T j → ℝ)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    {C R S ε β : ℝ}

def column1100 (S ε : ℝ) (j : Ω) (e : Σ a, D a) :=
  original1097 P (b j) Q.emb
    (roots1098 N Q freq t S (b j) ε (y j) (f j) e.1 e.2) (x j e.1 e.2) (w j e.1 e.2)

include hb hr in
theorem cascade1100 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ (c j).Sep ∧ ∀ a i k,
      (A j).Typed (I a) (x j a i k) ∧ (A j).Typed (I a) (w j a i k) ∧
      (∀ u, IsIntegral ℤ (x j a i k u)) ∧
      c j + Body.tap _ (up (clock967 (t a) S k - β)) (x j a i k) = c j ∧
      c j + Body.tap _ (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k) = c j) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let z := column1100 b Q N t freq P y f x w S ε
    let price := fun g : Ω → (Σ a, D a) → ℕ → ℝ =>
      Asymptotic.mk U (fun j =>
        (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (A j))
    price 0 - price (fun j => charges m α (b j) ε) ≤
      const U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m z price
  refine freeLoss1094 U L b hb hr A c (fun e : Σ a, D a => I e.1) z
    (fun e => N e.1) (fun e => F e.1) (fun e => freq e.1 0 e.2) (fun e => t e.1) α
    hC hc (fun e => hn e.1) hS (fun e => ht e.1) (fun e => hl e.1 e.2)
    (fun e => hi e.1) he ?_
  have hs := zero_le_one.trans ((le_max_left 1 (2*C)).trans hS.le)
  filter_upwards [ok] with j hj
  refine ⟨hj.2.1,?_⟩
  rintro ⟨a,i⟩
  have hscores := scores1098 N Q freq t S (b j) ε (y j) (f j) hj.1 (hb j) hs a i
    (fun k => hl' a k i)
  have hb₀ := bottom1099 hs hβ (hF a) (h a) (hh a) i
  have hu := hj.2.2 a i
  exact column1097 P (b j) Q.emb (roots1098 N Q freq t S (b j) ε (y j) (f j) a i)
    (x j a i) (w j a i) (L j).toPriceAt (A j) (c j) (I a)
    (fun k => clock967 (t a) S k - β) (fun k => height961 (h a) (clock967 (t a) S) k i)
    hj.2.1 hscores.1.le hscores.2 (fun k => (hu k).1) (fun k => (hu k).2.1)
    (fun k => (hu k).2.2.1) (fun k => (hu k).2.2.2.1) (fun k => (hu k).2.2.2.2)
    hb₀.1 hb₀.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.column1100
#print axioms Erdos366.Skeleton.Neutral.cascade1100
