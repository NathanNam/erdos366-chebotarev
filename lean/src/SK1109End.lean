import SK1108End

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
set_option maxHeartbeats 3000000
set_option maxRecDepth 71000

variable {Λ : Type} [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (Q : Arena K B)
    (I : Λ → Sector) (N : Λ → ℕ) (F t : Λ → ℝ) (freq : ∀ a, ℕ → D a → ℝ)
    (P : Finset Nat.Primes) {J : Ω → Type} [∀ j, Finite (J j)]
    (y : ∀ j, J j → ℝ) (T : ∀ j, Trial K (J j) (X j))
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    {C R S ε β : ℝ}


def mixed1109 (j : Ω) (a : Λ) (i : D a) (k : Fin (N a+1)) (u : X j) :=
  x j a i k u + symbol996 P (b j) K (w j a i k u)

omit [Fintype Λ] [∀ a, Fintype (D a)] [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem letters1109 (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u)) :
    ∀ j a i k u, IsIntegral ℤ (mixed1109 b N P x w j a i k u) :=
  fun j a i k u => (hx j a i k u).add (units997 P (b j) K (w j a i k u)).1

def trial1109 (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u)) (S : ℝ) (j : Ω) :=
  joint1106 N (T j) (mixed1109 b N P x w j) (last999 (b j)) (S^2) (letters1109 b N P x w hx j)

include hb hr in
theorem evaluated1109 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ ∀ a i k,
      (T j).env.Typed (I a) (x j a i k) ∧ (T j).env.Typed (I a) (w j a i k) ∧
      (T j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (T j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let trial := trial1109 b N P T x w hx S
    let load := fun j => load1107 N (last999 (b j)) freq t S (b j) (y j) m α
    let price := fun δ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ))
    price 0 - price ε ≤ const U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m trial load price
  let c := fun j => rest1107 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) m α
  let f := fun j => fee1106 (n:=last999 (b j)) m α (b j)
  let z := column1100 b Q N t freq P y f x w S 0
  let bill := fun g : Ω → (Σ a, D a) → ℕ → ℝ => Asymptotic.mk U (fun j =>
    (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (T j).env)
  have hz : price 0 = bill 0 := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact original1108 N (T j) (mixed1109 b N P x w j) (letters1109 b N P x w hx j)
      Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) m α hj.1
  have heq : price ε = bill (fun j => charges m α (b j) ε) := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact price1108 N (T j) (mixed1109 b N P x w j) (letters1109 b N P x w hx j)
      Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) m α hj.1 ε
  rw [hz,heq]
  have hz' : z = column1100 b Q N t freq P y f x w S ε := by
    funext j e
    unfold z column1100
    rw [same1098 N Q freq t S (b j) ε]
  unfold bill
  rw [hz']
  refine cascade1100 U L b hb hr (fun j => (T j).env) c Q I N F t freq P y f x w
    α h hC hc hn hS ht hl hl' hi he hβ hF hh ?_
  filter_upwards [ok] with j hj
  refine ⟨hj.1,(embed1105 (T j) (aux1106 (D:=D) (n:=last999 (b j)) N)).body_sep Q
    (L j).toPriceAt (load j 0),?_⟩
  intro a i k
  obtain ⟨hs,hw,hts,htw⟩ := hj.2 a i k
  exact ⟨hs,hw,hx j a i k,
    absorbs1108 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) m α hts,
    absorbs1108 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) m α htw⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixed1109
#print axioms Erdos366.Skeleton.Neutral.letters1109
#print axioms Erdos366.Skeleton.Neutral.trial1109
#print axioms Erdos366.Skeleton.Neutral.evaluated1109
