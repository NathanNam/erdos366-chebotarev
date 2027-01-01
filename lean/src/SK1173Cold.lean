import SK1172End
import SK1171End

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
open Finset Real Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 44000
variable {A : Type} {I D : A → Type} {N : A → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    {X S : Type} {ι : S → Type} (Q ρ : ∀ s, ι s → ℝ)
    (active : S → Prop) (m : S → ℝ) (α b κ δ M : ℝ)

def auxPay1173 (X : Type) : Var X ι → ℝ :=
  PowerPrice.extend X 0 (masked1172 active m α b 1)

omit [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] in
theorem clean1173 (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (H : ℝ)
    (f : Mark1106 D n → ℝ) (X : Type) :
    let y := common1076 (N:=N) freq t H b δ (weights1172 Q active m α b δ X) f
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1173 (ι:=ι) active m α b X)
    let fee := fee1076 (D:=D) (N:=N) (J:=Var X ι) f
    y + (-δ) • (fee + e) =
      common1076 (N:=N) freq t H b 0 (PowerPrice.extend X (PowerPrice.wt Q b) 0) f := by
  intro y e fee
  funext j
  rcases j with ((j|j)|j)
  · change _ + -δ * ((0:ℝ) + 0) = _
    rw [add_zero,mul_zero,add_zero]
    rfl
  · change weights1172 Q active m α b δ X j + -δ * (0 + auxPay1173 (ι:=ι) active m α b X j) = _
    change _ = PowerPrice.extend X (PowerPrice.wt Q b) 0 j
    rcases j with j|⟨i,k⟩
    · simp [weights1172,auxPay1173,PowerPrice.extend]
    by_cases ha : active i <;> simp [weights1172,auxPay1173,PowerPrice.extend,masked1172,ha,charges]
  · change δ*f j + -δ*(f j+0) = 0*f j
    ring
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P j)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (X j))
    (hV : ∀ j, (V j).Separates) (site : ℕ → J → Plane) (M : J → Prop)

include hv v in
theorem frozenLoss1173 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, M i → 0 < l i) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((R j).Typed J₀ ∧ ∀ i, M i →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (V j).Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (V j).Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => joint1106 N (raw1172 (R n) n hn (hsize n hn) (V n) (hV n) (site n))
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P x w n) (last999 n) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P x w hx n)
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (weights1172 q M mass (α+1/2) n δ (X n)) (fun _ => 1) α δ
    Asymptotic.mk Z.U (fun j => κ/ε *
      (A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) 0) -
       A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) ε))) ≤
      const Z.U (κ * ((∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S)) := by
  intro m mass trial load
  apply scale1159 _ _ _ _ hk he
  rw [transfer1159 Z v hv trial (fun n => load n 0),transfer1159 Z v hv trial (fun n => load n ε)]
  exact both1172 Z.U (Z.coldLab v).lab Z.b Z.b_pos (Z.coldLab v).rate
    (fun j => hsize _ (Z.b_pos j)) (fun j => R (Z.b j))
    N I F A.arena freq t P (fun j => x (Z.b j)) (fun j => w (Z.b j))
    q J₀ l (fun j => V (Z.b j)) (fun j => hV (Z.b j)) (fun j => site (Z.b j)) M α h hC hc hn hS ht hl hl' hi he hβ hF hh (fun j => hx (Z.b j))
    hl₀ hq (Eventually.of_forall fun j => ⟨A.generic_lab _,ok _ (Z.b_pos j)⟩)
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P j)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (X j))
    (hV : ∀ j, (V j).Separates) (site : ℕ → J → Plane) (M : J → Prop)

include hv v in
theorem penaltyCharge1173 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, M i → 0 < l i) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((R j).Typed J₀ ∧ ∀ i, M i →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (V j).Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (V j).Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => joint1106 N (raw1172 (R n) n hn (hsize n hn) (V n) (hV n) (site n))
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P x w n) (last999 n) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P x w hx n)
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (weights1172 q M mass (α+1/2) n δ (X n)) (fun _ => 1) α δ
    let full := fun (n : ℕ) =>
      fee1076 (D:=D) (N:=N) (J:=Var (X n) ι) (fee1106 (n:=last999 n) (fun _ => 1) α n) +
        addFee1158 (D:=D) (N:=N) (n:=last999 n) (auxPay1173 (ι:=ι) M mass (α+1/2) n (X n))
    ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      let T := trial (Z.b j) (Z.b_pos j)
      let y := load (Z.b j) ε
      κ/ε * (T.price A.arena A.cold (y + (-ε) • full (Z.b j)) - T.price A.arena A.cold y) ≤
        κ * ((∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) + η := by
  intro m mass trial load full η hη
  have hloss := frozenLoss1173 Z v hv hsize R N I F freq t P x w q J₀ l V hV site M hk α h
    hC hc hn hS ht hl hl' hi he hβ hF hh hx hl₀ hq ok
  have eq (n : ℕ) : load n ε + (-ε) • full n = load n 0 := by
    have hz : weights1172 q M mass (α+1/2) n 0 (X n) =
        PowerPrice.extend (X n) (PowerPrice.wt q n) 0 := by
      funext z
      rcases z with z|⟨i,k⟩
      · rfl
      by_cases h : M i <;> simp [weights1172,PowerPrice.extend,masked1172,h,charges]
    unfold load load1107
    rw [hz]
    exact clean1173 q M mass (α+1/2) n ε freq t S (fee1106 (n:=last999 n) (fun _ => 1) α n) (X n)
  simp only at hloss
  rw [← Asymptotic.mk_const] at hloss
  filter_upwards [Asymptotic.mk_le.mp hloss η hη] with j hj
  dsimp only
  rw [eq]
  exact hj
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.auxPay1173
#print axioms Erdos366.Skeleton.Neutral.clean1173
#print axioms Erdos366.Skeleton.Neutral.frozenLoss1173
#print axioms Erdos366.Skeleton.Neutral.penaltyCharge1173
