import CN11Paid
import CN11Fast
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

open Erdos366.ReadingGate
open OAI.NumberTheory.Transcendence.Tensor

/-- The initial list may include other readings. It only has to contain
the actual enlarged markers, and need not run in packet order. -/
def Restores (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (K : Type) [Fintype K] (G : ℕ)
    (tag : β → Sector) (m : β → Multiplier E)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (R : List (Entry β E)) (c : β → ℝ) (ε M : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ {Q : Z.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx Z.series Q) (j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))),
    (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j →
    ∀ (R₀ : K → List (Entry β E)), (∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r) →
    ∀ (order : List K), (∀ a, a ∈ order) →
    ∀ q : List (Request Z.series (fun i => P i × Box K (batch G) (fun l => Residue (m l)))),
    (∀ b ∈ schedule Z new c ε R₀ R order, b ∈ q) →
    ∀ restore : List K,
    let l := (schedule Z old c ε R₀ [] restore).map
      (along (fun i => (Prod.fst : P i × Box K (batch G) (fun l => Residue (m l)) → P i)))
    let extra := sequential (q ++ l) Δ j - sequential q Δ j
    0 ≤ extra ∧ extra ≤ Asymptotic.const Z.U (charge p G tag ε R₀ R restore) ∧
    ((∀ a ∈ restore, ∀ r ∈ R₀ a, r.aut ∉ used R r.leaf) → extra = 0) ∧
    ∀ ω : ℝ, 0 < ω → Growth n G p ω tag ε R₀ →
      extra ≤ Asymptotic.const Z.U (restore.length * (batch G:ℝ) * ω / (G:ℝ)^A)

theorem bound {m : β → Multiplier E} {M A : ℝ} {n : ℕ}
    (rate : (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^A)
    (step : Step v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Expanded m a (old a) (new a))
    (dec : Decodes Z Γ K G tag m new R c ε) :
    Restores Z Γ K G tag m old new R c ε M n A := by
  intro Q _ _ Δ j ext R₀ sep order all q contains restore l extra
  have lo : 0 ≤ extra := sub_nonneg.mpr (append_lower q l Δ j)
  have hi : extra ≤ Asymptotic.const Z.U (charge p G tag ε R₀ R restore) := by
    refine sub_le_iff_le_add'.mpr ?_
    have h := after_bound q (menu Z m old R₀ R c ε restore) Δ j
    rw [requests_eq,total] at h
    refine h ?_
    intro D _ _ Ξ k e sup
    refine individual (Z := Z) step he old new ex dec (ext.trans e) R₀ sep order all restore ?_
    exact fun b hb => sup b (contains b hb)
  refine ⟨lo,hi,?_,?_⟩
  · intro disjoint
    rw [charge_zero p G tag ε R₀ R restore disjoint,map_zero] at hi
    exact le_antisymm hi lo
  · intro ω hw growth
    exact hi.trans (Asymptotic.const_le.mpr
      (negligible v.resPrime.property hw he growth rate R restore))

end
end Erdos366.RestoreGate
