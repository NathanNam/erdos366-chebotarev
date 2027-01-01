import SK1823End
import SK1824End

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


open Erdos366.SplitDigits
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ}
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
open Erdos366.FreshGate Erdos366.RestoreGate

open Erdos366.ReadingGate OAI.NumberTheory.Transcendence.Tensor

theorem each1825 {m : β → Section1817 E} {M : ℝ}
    (step : Step1821 v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (ex : ∀ a, Enlarged1821 m a (old a) (new a))
    (dec : Decodes1821 Z Γ K G tag m new R c ε)
    {j : ∀ i, Q i → P i × Box K (batch G) (fun l => (m l).A)}
    (ext : (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))).Ext Δ j)
    (R₀ : K → List (Entry β E)) (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (order : List K) (all : ∀ a, a ∈ order) (restore : List K)
    (sup : ∀ b ∈ schedule Z new c ε R₀ R order,
      Δ.Supplies b.probe (fun i => b.port i ∘ j i)) :
    ∀ w ∈ menu1824 Z m old R₀ (restore.flatMap R₀) c ε restore,
      Δ.inc w.1.probe (fun i => w.1.port i ∘ j i) ≤ Asymptotic.const Z.U w.2 := by
  have ld := queue_loaded (Z := Z) (Δ := Δ) (R := R) (c := c) (ε := ε) new R₀ order all j sup
  have tap := dec Δ j ext R₀ ld
  have hd := Ctx.supplies_tap.mp tap
  intro w hw
  obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := List.mem_map.mp hw
  have hr₀ : r ∈ R₀ a := by
    obtain ⟨r',hr',hh⟩ := List.mem_flatMap.mp hr
    obtain ⟨_,_,heq⟩ := List.mem_map.mp hh
    have er : r' = r := congrArg Prod.fst heq
    rw [← er]
    exact hr'
  exact recover1823 step he a (old a) (new a) (ex a) ext (ld a) hd r hr₀ (sep a r hr₀) k
    _ (List.mem_flatMap.mpr ⟨a,ha,hr₀⟩)

def restores1825 (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (K : Type) [Fintype K] (G : ℕ)
    (tag : β → Sector) (m : β → Section1817 E)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (R : List (Entry β E)) (c : β → ℝ) (ε M : ℝ) (n : ℕ) (A : ℝ) :=
  ∀ {Q : Z.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx Z.series Q) (j : ∀ i, Q i → P i × Box K (batch G) (fun l => (m l).A)),
    (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))).Ext Δ j →
    ∀ (R₀ : K → List (Entry β E)), (∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r) →
    ∀ (order : List K), (∀ a, a ∈ order) →
    ∀ q : List (Request Z.series (fun i => P i × Box K (batch G) (fun l => (m l).A))),
    (∀ b ∈ schedule Z new c ε R₀ R order, b ∈ q) →
    ∀ restore : List K,
    let l := (schedule Z old c ε R₀ [] restore).map
      (along (fun i => (Prod.fst : P i × Box K (batch G) (fun l => (m l).A) → P i)))
    let extra := sequential (q ++ l) Δ j - sequential q Δ j
    0 ≤ extra ∧ extra ≤ Asymptotic.const Z.U (charge p G tag ε R₀ (restore.flatMap R₀) restore) ∧
    ∀ ω : ℝ, 0 < ω → Growth n G p ω tag ε R₀ →
      extra ≤ Asymptotic.const Z.U (restore.length * (batch G:ℝ) * ω / (G:ℝ)^A)

theorem list1825 {m : β → Section1817 E} {M A : ℝ} {n : ℕ}
    (rate : (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^A)
    (step : Step1821 v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (ex : ∀ a, Enlarged1821 m a (old a) (new a))
    (dec : Decodes1821 Z Γ K G tag m new R c ε) :
    restores1825 Z Γ K G tag m old new R c ε M n A := by
  intro Q _ _ Δ j ext R₀ sep order all q contains restore l extra
  have lo : 0 ≤ extra := sub_nonneg.mpr (append_lower q l Δ j)
  have hi : extra ≤ Asymptotic.const Z.U (charge p G tag ε R₀ (restore.flatMap R₀) restore) := by
    refine sub_le_iff_le_add'.mpr ?_
    have h := after_bound q (menu1824 Z m old R₀ (restore.flatMap R₀) c ε restore) Δ j
    rw [requests_eq1824,total1824] at h
    refine h ?_
    intro D _ _ Ξ k e sup
    refine each1825 (Z := Z) step he old new ex dec (ext.trans e) R₀ sep order all restore ?_
    exact fun b hb => sup b (contains b hb)
  refine ⟨lo,hi,?_⟩
  · intro ω hw growth
    exact hi.trans (Asymptotic.const_le.mpr
      (negligible v.resPrime.property hw he growth rate (restore.flatMap R₀) restore))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.each1825
#print axioms Erdos366.Skeleton.Neutral.restores1825
#print axioms Erdos366.Skeleton.Neutral.list1825
