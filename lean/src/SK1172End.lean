import SK1172One
import SK1172Copy
import SK1172Free
import SK1172Convert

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


section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B K : Type} [Field B] [CharZero B] [Field K] {p : Nat.Primes} {Ω : Type}
    (U : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℕ) (hb : ∀ j, 0 < b j)
    (hr : Rate U L (fun j => (b j:ℝ)))
    {X : Ω → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, (b j)^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ j a, D a → Fin (N a+1) → X j → K)
    (hu : ∀ j a i k x, IsIntegral ℤ (r j a i k x))
    (Q : Arena K B) (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ i, ι i → ℝ) (I : J → Sector) (l : J → ℝ)
    {S ε : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000

def weights1172 {J : Type} {ι : J → Type} (q : ∀ i, ι i → ℝ)
    (M : J → Prop) (m : J → ℝ) (α b δ : ℝ) (X : Type) : Var X ι → ℝ :=
  PowerPrice.extend X (PowerPrice.wt q b) (masked1172 M m α b δ)

variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (X j))
    (hV : ∀ j, (V j).Separates) (site : Ω → J → Plane) (M : J → Prop)

include hr in
theorem ordinary1172 (hS : 1 < S) (hl : ∀ i, M i → 0 < l i)
    (he : 0 < ε) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ (R j).Typed I ∧
      ∀ i, M i → ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((R j).coeff i k)) :
    let mass := fun i => (I i).mass / l i
    let T := fun j => raw1172 (R j) (b j) (hb j) (hsize j) (V j) (hV j) (site j)
    let trial := fun j => joint1106 N (T j) (r j) (last999 (b j)) (S^2) (hu j)
    let y := fun j δ => weights1172 q M mass (α+1/2) (b j) δ (X j)
    let load := fun j δ => load1107 N (last999 (b j)) freq t S (b j) (y j δ) m α 0
    let price := fun δ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ))
    price 0 - price ε ≤ const U (ε * ∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) := by
  intro mass T trial y load price
  let c := fun j => frozen1172 (R j) (b j) N (r j) Q (L j).toPriceAt freq t S m α q (V j)
  let z := fun j => signal1159 (R j) (b j) N Q freq t S m α q
  let cost := fun g : Ω → J → ℕ → ℝ => Asymptotic.mk U (fun j =>
    (c j + ∑ i, (cut1086 (L j).lab (z j i) (last999 (b j)) (g j i)).atSite (site j i)).cost (R j).env)
  have eq (δ : ℝ) : price δ = cost (fun j => masked1172 M mass (α+1/2) (b j) δ) := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact convert1172 (R j) (b j) (hb j) (hsize j) N (r j) (hu j) Q (L j).toPriceAt
      freq t S m α q (V j) (hV j) (site j) hj.1 _ (fun i => by
        by_cases h : M i <;> simp [masked1172,h,charges])
  have hz : price 0 = cost 0 := by
    rw [eq]
    congr 1
    funext j i k
    by_cases h : M i <;> simp [masked1172,h,charges]
  rw [hz,eq ε]
  refine many1172 U L (fun j => (b j:ℝ)) (fun j => Nat.cast_pos.mpr (hb j)) hr
    (fun j => (R j).env) c I z l site M (α+1/2) hS hl he ?_
  filter_upwards [ok] with j hj
  refine ⟨(Body.sep_view (hV j)).add_right _,?_⟩
  intro i hi
  refine ⟨(R j).signal_typed hj.2.1 _ _ i,?_,?_⟩
  · exact score1159 (R j) (b j) N Q (L j).toPriceAt freq t S m α q hj.1 i (l i) (hq i hi)
  intro q'
  dsimp only [c,frozen1172]
  rw [add_assoc (Body.view _ _) _ q']
  exact free1172 (R j) (b j) N Q (L j).toPriceAt freq t S m α q (V j) _ i (hj.2.2 i hi) _
end

section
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

variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (X j))
    (hV : ∀ j, (V j).Separates) (site : Ω → J → Plane) (M : J → Prop)

include hr in
theorem both1172 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, M i → 0 < l i) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧
      ((R j).Typed J₀ ∧ ∀ i, M i →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (V j).Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (V j).Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let T := fun j => raw1172 (R j) (b j) (hb j) (hsize j) (V j) (hV j) (site j)
    let trial := trial1109 (fun j => (b j:ℝ)) N P T x w hx S
    let y := fun j δ => weights1172 q M mass (α+1/2) (b j) δ (X j)
    let load := fun j δ τ => load1107 N (last999 (b j)) freq t S (b j) (y j δ) (fun _ => 1) α τ
    let price := fun δ τ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ τ))
    price 0 0 - price ε ε ≤ const U (ε * ((∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) +
      ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S)) := by
  intro m mass T trial y load price
  have ho : price 0 0 - price ε 0 ≤ const U (ε * ∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) := by
    exact ordinary1172 U L b hb hr hsize R N (mixed1109 (fun j => (b j:ℝ)) N P x w)
      (letters1109 (fun j => (b j:ℝ)) N P x w hx) Q freq t (fun _ => 1) α q J₀ l V hV site M
      ((le_max_left _ _).trans_lt hS) hl₀ he hq (ok.mono fun _ hj => ⟨hj.1,hj.2.1⟩)
  have hca : price ε 0 - price ε ε ≤ const U (ε * ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) := by
    exact evaluated1170 U L (fun j => (b j:ℝ)) (fun j => Nat.cast_pos.mpr (hb j)) hr Q
      I N F t freq P (fun j => y j ε) T x w α h hC hc hn hS ht hl hl' hi he hβ hF hh hx
      (ok.mono fun _ hj => ⟨hj.1,hj.2.2⟩)
  rw [mul_add,map_add,← sub_add_sub_cancel (price 0 0) (price ε 0) (price ε ε)]
  exact add_le_add ho hca
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weights1172
#print axioms Erdos366.Skeleton.Neutral.ordinary1172
#print axioms Erdos366.Skeleton.Neutral.both1172
