import SK1173Physical
import SK1173Cold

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


open Erdos366.Noise
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {U : ℕ → Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)]
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    {L : ℕ → Type} [∀ j, Field (L j)] (σ : ∀ j, L j →+* K)
    (f : ∀ j a, U j → Fin (N a) → D a → L j)
    (hf : ∀ j a s k i, IsIntegral ℤ (f j a s k i))
    (w : ∀ j : ℕ, P → L j)
    (hw : ∀ j (p : P), IsPrimitiveRoot (w j p) (gridSize j p.val - 1))
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (Space1149 (U j) D N P j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig (L j) (Space1149 (U j) D N P j) ι)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (Space1149 (U j) D N P j))
    (hV : ∀ j, (V j).Separates) (site : ℕ → J → Plane) (M : J → Prop)

include hv v hw hf in
theorem installed1173 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hl₀ : ∀ i, M i → 0 < l i) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((mapped332 (R j) (σ j)).Typed J₀ ∧ ∀ i, M i →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((mapped332 (R j) (σ j)).coeff i k)) ∧ ∀ a i k,
      (mapped332 (R j) (σ j)).env.Typed (I a) (bare1170 N P σ f j a i k) ∧ (mapped332 (R j) (σ j)).env.Typed (I a) (noise1170 N P U D j a i k) ∧
      (V j).Has (up (clock967 (t a) S k - β)) (bare1170 N P σ f j a i k) ∧
      (V j).Has (up (height961 (h a) (clock967 (t a) S) k i)) (noise1170 N P U D j a i k)) :
    ∃ r : ∀ j : ℕ, P → L j, ∃ hr : ∀ j (p : P), IsPrimitiveRoot (r j p) (gridSize j p.val - 1),
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => extend197 (σ n)
      (joint1106 N (raw1172 (R n) n hn (hsize n hn) (V n) (hV n) (site n))
        (samples1143 (f n) (word1135 P n (r n))) (last999 n) (S^2)
        (integral1145 P n (r n) (hr n) (f n) (hf n)))
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (weights1172 q M mass (α+1/2) n δ (Space1149 (U n) D N P n)) (fun _ => 1) α δ
    let full := fun (n : ℕ) =>
      fee1076 (D:=D) (N:=N) (J:=Var (Space1149 (U n) D N P n) ι) (payment1128 (n:=last999 n) (fun _ _ _ => 1) α n) +
        addFee1158 (D:=D) (N:=N) (n:=last999 n) (auxPay1173 (ι:=ι) M mass (α+1/2) n (Space1149 (U n) D N P n))
    ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      let T := trial (Z.b j) (Z.b_pos j)
      let y := load (Z.b j) ε
      κ/ε * (T.price A.arena A.cold (y + (-ε) • full (Z.b j)) - T.price A.arena A.cold y) ≤
        κ * ((∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) + η := by
  choose r hr hs using fun j => roots1160 (σ j) P j (w j) (hw j)
  refine ⟨r,hr,?_⟩
  intro m mass trial load full η hη
  have hpay := penaltyCharge1173 Z v hv hsize (fun j => mapped332 (R j) (σ j)) N I F freq t P
    (bare1170 N P σ f) (noise1170 N P U D) q J₀ l V hV site M hk α h hC hc hn hS ht hl hl' hi he hβ hF hh
    (integral1170 N P σ f hf) hl₀ hq ok η hη
  filter_upwards [hpay] with j hj
  dsimp only [trial]
  rw [physical1173 N P σ f hf r hr hs _ _ _ _ _ _ _ _]
  exact hj


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.installed1173
