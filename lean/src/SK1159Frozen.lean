import SK1159Cold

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


include hv v in
theorem frozenLoss1159 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, 0 < l i) (hi₀ : ∀ i, 0 < (J₀ i).mass) (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((R j).Typed J₀ ∧ ∀ i, (R j).top i = S^2 ∧
        ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (R j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (R j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => joint1106 N (cut1158 (R n) n hn (hsize n hn))
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P x w n) (last999 n) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P x w hx n)
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (original1158 q mass α n δ (X n)) m α δ
    Asymptotic.mk Z.U (fun j => κ/ε *
      (A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) 0) -
       A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) ε))) ≤
      const Z.U (κ * ((∑ i, cost1082 1 (mass i) α S) + ∑ i, cost1082 R₀ (m i) α S)) := by
  intro m mass trial load
  apply scale1159 _ _ _ _ hk he
  rw [transfer1159 Z v hv trial (fun n => load n 0),transfer1159 Z v hv trial (fun n => load n ε)]
  exact both1159 Z.U (Z.coldLab v).lab Z.b Z.b_pos (Z.coldLab v).rate
    (fun j => hsize _ (Z.b_pos j)) (fun j => R (Z.b j))
    N I F A.arena freq t P (fun j => x (Z.b j)) (fun j => w (Z.b j))
    q J₀ l α h hC hc hn hS ht hl hl' hi he hβ hF hh (fun j => hx (Z.b j))
    hl₀ hi₀ hq (Eventually.of_forall fun j => ⟨A.generic_lab _,ok _ (Z.b_pos j)⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frozenLoss1159
