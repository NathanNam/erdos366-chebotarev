import SK1109End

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


open Gauss Finset Real Asymptotic
attribute [local instance] Cone.costs
set_option maxHeartbeats 4000000
set_option maxRecDepth 82000
variable {E₀ K : Type} [Field E₀] [NumberField E₀] [Field K] [CharZero K] [IsAlgClosed K]
    {ι : E₀ →+* K} {G₀ : Gauss.System ι} (Z : Gauss.Zoom G₀)
    {X : ℕ → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {Λ : Type} [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (I : Λ → Sector) (N : Λ → ℕ) (F t : Λ → ℝ) (freq : ∀ a, ℕ → D a → ℝ)
    (P : Finset Nat.Primes) {J : ℕ → Type} [∀ j, Finite (J j)]
    (y : ∀ j, J j → ℝ) (T : ∀ j, Trial K (J j) (X j))
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P j)
    {C R S ε β : ℝ}


theorem cold1110 (v : FinPlace E₀) (hv : G₀.Valid)
    (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (ok : ∀ j, ∀ a i k,
      (T j).env.Typed (I a) (x j a i k) ∧ (T j).env.Typed (I a) (w j a i k) ∧
      (T j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (T j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let tr := trial1109 (fun j : ℕ => (j:ℝ)) N P T x w hx S
    let load := fun j : ℕ => load1107 N (last999 j) freq t S j (y j) m α
    let price := fun δ => Asymptotic.mk Z.U (fun j =>
      G₀.coldPrice (tr (Z.b j)) (load (Z.b j) δ))
    price 0 - price ε ≤ const Z.U (ε * ∑ i, cost1082 R (m i) α S) := by
  intro m tr load price
  have agree (δ : ℝ) : price δ = Asymptotic.mk Z.U (fun j =>
      (tr (Z.b j)).price G₀.arena (G₀.lab (Z.cold v j)) (load (Z.b j) δ)) :=
    Asymptotic.mk_eq.mpr (Z.loss_cold hv v tr (fun j => load j δ))
  rw [agree,agree]
  exact evaluated1109 Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    G₀.arena I N F t freq P (fun j => y (Z.b j)) (fun j => T (Z.b j))
    (fun j => x (Z.b j)) (fun j => w (Z.b j)) α h hC hc hn hS ht hl hl' hi he hβ hF hh
    (fun j => hx (Z.b j)) (Eventually.of_forall fun j =>
      ⟨G₀.generic_lab (Z.cold v j),ok (Z.b j)⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold1110
