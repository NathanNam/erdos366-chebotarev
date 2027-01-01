import SK653End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

variable [Fintype K]

theorem length654 (ρ : K → ℝ) (a : ℕ → ι → ℂ) (bs : List (Erdos366.Chain.Link K ι)) :
    (circuit ρ a bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [circuit,List.length_cons,ih]

theorem run654 (ρ : K → ℝ) (a : ℕ → ι → ℂ) (bs : List (Erdos366.Chain.Link K ι))
    (w : ι → ℂ) (f z : K → ℂ) (p : Fin (circuit ρ a bs).length → Fin N)
    (hf : ∀ (i : Fin bs.length) (j : Fin (circuit ρ a bs).length), i.val = j.val →
      ∀ k, f ((bs.get i).e k) = ω^(p j).val) :
    Erdos366.Change.run w (f*z) (circuit ρ a bs) =
      roll645 ω w z (circuit ρ a bs) p := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [circuit] at p hf ⊢
    have hh : rotateRow ρ b.e (f*z) = ω^(p 0).val • rotateRow ρ b.e z :=
      edge653 ρ b.e (hf 0 0 rfl)
    have ht := ih (fun i => p i.succ) (fun i j hij =>
      hf i.succ j.succ (congrArg Nat.succ hij))
    rw [Erdos366.Change.run,roll645,ht]
    simp only [from_factors,hh]

def grid654 (ρ : K → ℝ) (a : ℕ → ι → ℂ) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (ω : ℂ) (p : Fin (circuit ρ a bs).length → Fin N) : K → ℂ :=
  phase653 hb ω (fun i => p (Fin.cast (length654 ρ a bs).symm i))

theorem exact654 (ρ : K → ℝ) (a : ℕ → ι → ℂ) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hw : IsPrimitiveRoot ω N) (hn : 0 < N) {z : K → ℂ} (hz : z ∈ torus ρ)
    (p : Fin (circuit ρ a bs).length → Fin N) :
    let f := grid654 ρ a hb ω p
    (∀ j, f j ^ N = 1) ∧ (∀ i, f (e i) = 1) ∧ f*z ∈ torus ρ ∧
      ∀ w, Erdos366.Change.run w (f*z) (circuit ρ a bs) =
        roll645 ω w z (circuit ρ a bs) p := by
  intro f
  obtain ⟨ha,he,hi,ht⟩ := activate653 hb hw hn
    (fun i => p (Fin.cast (length654 ρ a bs).symm i)) hz
  refine ⟨ha,he,ht,fun w => run654 ρ a bs w f z p ?_⟩
  intro i j hij k
  have hij' : Fin.cast (length654 ρ a bs).symm i = j := Fin.ext hij
  exact (hi i k).trans (by rw [hij'])

theorem ideal654 (ρ : K → ℝ) (T : H) (a : ℕ → ι → ℂ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hw : IsPrimitiveRoot ω N) (hn : 0 < N) {z : K → ℂ} (hz : z ∈ torus ρ)
    (ha : Aligned ρ T bs) (p : Fin (circuit ρ a bs).length → Fin N) (u : ι → ℂ) :
    Erdos366.Chain.ideal ρ T (grid654 ρ a hb ω p * z) a u bs =
      (inlet T bs)⁻¹ *ᵥ (roll645 ω (T *ᵥ u) z (circuit ρ a bs) p).W := by
  have hh := exact654 ρ a hb hw hn hz p
  rw [exact_chain ρ T ha (torus_subset ρ hh.2.2.1) a u,hh.2.2.2]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.length654
#print axioms Erdos366.Skeleton.Neutral.run654
#print axioms Erdos366.Skeleton.Neutral.grid654
#print axioms Erdos366.Skeleton.Neutral.exact654
#print axioms Erdos366.Skeleton.Neutral.ideal654
