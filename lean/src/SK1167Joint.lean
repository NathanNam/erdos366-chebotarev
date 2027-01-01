import SK1167Actual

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


open Gauss MvPolynomial Erdos366.Hermite Erdos366.Affine
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 4900000
set_option maxRecDepth 87000
variable {Λ X K F J : Type} [Field K] [NumberField K] [Field F] [CharZero F] {ι : K →+* F}
    (S₀ : Gauss.System ι) {I D : Λ → Type} (N : Λ → ℕ) [Fintype Λ] [Finite J]
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] [∀ a, Fintype (I a)]
    (T : Trial F J X) (r c : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))
    (b : ℕ) (W : ∀ a, Plan692 (I a) (D a) (N a)) {φ : K →+* ℂ}
    (R : ∀ a, Run692 K (W a) φ)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (I a) K))
    (Phi : ∀ a, MvPolynomial (I a) K)
local notation "ν₀" => Layout1106 D N J n
local notation "L₀" => S₀.cold.lab
local notation "τ₀" => S₀.arena.emb
local notation "Y₀" => fun a => ray1113 (W a) (R a) ι (place1076 (J:=J) (P:=Mark1106 D n) a) (r a) (c a)
local notation "Z₀" => fun a => placed1119 (W a) ι (place1076 (J:=J) (P:=Mark1106 D n) a) (Z a)


variable (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S ε κ M : ℝ)
  (y s pay : J → ℝ) (fee : Mark1106 D n → ℝ)
local notation "v₀" => common1076 (N:=N) freq t S b ε y fee
local notation "s₀" => change1076 (P:=Mark1106 D n) W s +
  (b:ℝ) • addFee1158 (D:=D) (N:=N) (n:=n) pay
local notation "w₀" => state1075 v₀ (s₀) κ b M

/-- Spectral 4864–69 for the specified state, including the deformed
multiplier and the remaining legs at their old sites. -/
theorem joint1167
    (hn : n+1 = b^2)
    (hP : ∀ a, constantCoeff (Phi a) = 0)
    (hZ : ∀ a i j, constantCoeff (Z a i j) = 0)
    (hk : 0 ≤ κ) (hM : 0 ≤ M) (he : 0 ≤ ε) (hf : ∀ p, 0 ≤ fee p)
    (hs : ∀ a, (∀ i, κ*M ≤ score1167 W freq t S κ a i) ∧
      ∀ i k, (W a).l k < (W a).l i →
        κ*M ≤ score1167 W freq t S κ a ((W a).e i) - score1167 W freq t S κ a ((W a).e k)) :
    (deform197 (joint1106 N T r n H hr) (fun u k =>
      (∏ a, phi1167 (J:=J) N W Phi ι n a ^ b) *
        array1118 N T r n H hr b (Y₀) (Z₀) u k)).mapCoeff (S₀.arena.eval w₀) ∈
      (perturbed1167 S₀ N T r c n H b W R w₀).lower := by
  have hb : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hn
    simp at hn
  exact apply1167 S₀ N T r c n H hr b W R Z Phi w₀ hn hP hZ
    (markers1167 S₀ W freq t S b ε κ M y s pay fee he hf)
    (fun a => basis1167 S₀ W freq t S b ε κ M y s pay fee a hb hk hM (hs a).1 (hs a).2)

omit [∀ a, Fintype (I a)] in
/-- Finite collection of systems, with a threshold independent of b,
auxiliary legs, assignments and penalty data. -/
theorem uniform1167 {U : Type} [Finite U] (plans : U → ∀ a, Plan692 (I a) (D a) (N a))
    (C : ℝ) (h₀ : ∀ v a, (plans v a).l = freq a 0)
    (hl : ∀ v a (j : Fin (plans v a).bs.length), ((plans v a).bs.get j).l = freq a (j.val+1))
    (hp : ∀ a (j : Fin (N a+1)) i, 0 < freq a j.val i) :
    ∀ᶠ s' : ℝ in atTop, ∀ t' : Λ → ℝ, (∀ a, t' a ≤ C*s') → ∀ v a,
      (∀ i, κ*M ≤ score1167 (plans v) freq t' s' κ a i) ∧
      ∀ i k, (plans v a).l k < (plans v a).l i →
        κ*M ≤ score1167 (plans v) freq t' s' κ a ((plans v a).e i) -
          score1167 (plans v) freq t' s' κ a ((plans v a).e k) := by
  have hall := eventually_all.mpr fun v => eventually_all.mpr fun a =>
    spacing1167 (plans v a) (freq a) κ M C (h₀ v a) (hl v a) (hp a)
  filter_upwards [hall] with s' hs' t' ht' v a
  exact hs' v a (t' a) (ht' a)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1167
#print axioms Erdos366.Skeleton.Neutral.uniform1167
