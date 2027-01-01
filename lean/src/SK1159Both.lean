import SK1159Ordinary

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
variable {B K : Type} [Field B] [CharZero B] [Field K] [CharZero K] [IsAlgClosed K] {p : Nat.Primes} {Ω : Type}
    (U : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℕ) (hb : ∀ j, 0 < b j)
    (hr : Rate U L (fun j => (b j:ℝ)))
    {X : Ω → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, (b j)^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (Q : Arena K B) (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000

include hr in
theorem both1159 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, 0 < l i) (hi₀ : ∀ i, 0 < (J₀ i).mass) (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧
      ((R j).Typed J₀ ∧ ∀ i, (R j).top i = S^2 ∧
        ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (R j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (R j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let T := fun j => cut1158 (R j) (b j) (hb j) (hsize j)
    let trial := trial1109 (fun j => (b j:ℝ)) N P T x w hx S
    let y := fun j δ => original1158 q mass α (b j) δ (X j)
    let load := fun j δ τ => load1107 N (last999 (b j)) freq t S (b j) (y j δ) m α τ
    let price := fun δ τ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ τ))
    price 0 0 - price ε ε ≤ const U (ε * ((∑ i, cost1082 1 (mass i) α S) +
      ∑ i, cost1082 R₀ (m i) α S)) := by
  intro m mass T trial y load price
  have ho : price 0 0 - price ε 0 ≤ const U (ε * ∑ i, cost1082 1 (mass i) α S) := by
    exact ordinary1159 U L b hb hr hsize R N (mixed1109 (fun j => (b j:ℝ)) N P x w)
      (letters1109 (fun j => (b j:ℝ)) N P x w hx) Q freq t m α q J₀ l
      ((le_max_left _ _).trans_lt hS) hl₀ hi₀ he hq (ok.mono fun _ hj => ⟨hj.1,hj.2.1⟩)
  have hca : price ε 0 - price ε ε ≤ const U (ε * ∑ i, cost1082 R₀ (m i) α S) := by
    exact evaluated1109 U L (fun j => (b j:ℝ)) (fun j => Nat.cast_pos.mpr (hb j)) hr Q
      I N F t freq P (fun j => y j ε) T x w α h hC hc hn hS ht hl hl' hi he hβ hF hh hx
      (ok.mono fun _ hj => ⟨hj.1,hj.2.2⟩)
  rw [mul_add,map_add,← sub_add_sub_cancel (price 0 0) (price ε 0) (price ε ε)]
  exact add_le_add ho hca

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.both1159
