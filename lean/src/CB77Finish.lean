import CB77Precision
import CB77Matrix
namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate

variable {β : Type}

/-- The same literal output works for all sufficiently large energy
cutoffs, all local precisions above the order threshold, and all
admissible frame sizes. The markers are physical windows on raw letters. -/
theorem marked_coordinates [Finite β] {I : Sector} {t : Tree β Unit} {w f : β → ℕ}
    {G : ℕ} {lo hi : β → ℝ} {a b U h : ℝ}
    {hd : 0 < d} {δ : 𝓞 E} {Ω : World Z.series}
    {A : β → Set (Fin d → 𝓞 E)} [∀ l, Finite ↥(A l)]
    {M : β → Matrix (Fin d) (Fin d) (𝓞 E)}
    {x : ∀ i, Ω.Val (fun _ => ↥(A i))} {z : Ω.Val (fun _ => Extension d δ)}
    (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) (hU : 0 ≤ U)
    (height : U/3^depth t ≤ h) (ord : Ordered I t) (down : Downward G t f)
    (cover : ∀ i, 0 < w i → 0 < lo i ∧ Icc a b ⊆ Icc (lo i) (hi i))
    (mark : Leaves (fun B i => Marked Z ι σ Ω B (w i) (1/(2:ℝ)^f i)
      (lo i) (hi i) (Real.exp (-((Real.log G)^2))) U (x i)) t)
    (typed : Ω.Typed (rootSector t) z)
    (through : Erdos366.ImageGate.Through Ω I t (fun i => letter δ (M i) Ω (x i)) z h) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ, max 1 (total w t) + n - 1 ≤ L →
      (∃ m : ℕ, L < m ∧ n ≤ p^(m-L)) ∧
      ∀ m : ℕ, L < m → n ≤ p^(m-L) → ∀ k,
        Ω.Has (arithmetic Z (rootSector t) ι σ 0 (total w t) L m
          (rise 0 (U/3^depth t) (Icc (a/κ) (b/κ))))
          (fun r u => modO (p^L) (coeff hd δ k (z r u))) := by
  let ε := Real.exp (-((Real.log G)^2))
  let cost := fun i => (1/(2:ℝ)^f i*hi i*Real.exp ε/κ)*U
  obtain ⟨N,hN,budgets⟩ := precision v.resPrime (b/κ*U) cost
  refine ⟨N,hN,fun n hn L hL => ⟨(budgets n hn L).1,?_⟩⟩
  intro m hm hp
  obtain ⟨root,leaf⟩ := (budgets n hn L).2 m hp
  have hJ : 1 ≤ max 1 (total w t) := le_max_left _ _
  refine literal_coordinates (hd := hd) (x := fun i => letter δ (M i) Ω (x i))
    hκ hJ (hN.trans hn) hL hm ha hab hU root height ord (le_max_right ..)
    down cover (pass_leaves ?_ mark) typed through
  intro B i reading
  exact matrix_input hd δ (M i) hκ hJ (hN.trans hn) hL hm hU (by positivity)
    (fun pos => ⟨(cover i pos).1,leaf i⟩) reading

end
end Erdos366.MarkerGate
