import CN11Coordinate
import CN11Total
import CN11Queue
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

/-- Once an enlarged schedule is available, every old request has its
individual bound. The same context suffices for all the bounds. -/
theorem individual {m : β → Multiplier E} {M : ℝ}
    (step : Step v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Expanded m a (old a) (new a))
    (dec : Decodes Z Γ K G tag m new R c ε)
    {j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ext : (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j)
    (R₀ : K → List (Entry β E)) (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (order : List K) (all : ∀ a, a ∈ order) (restore : List K)
    (sup : ∀ b ∈ schedule Z new c ε R₀ R order,
      Δ.Supplies b.probe (fun i => b.port i ∘ j i)) :
    ∀ w ∈ menu Z m old R₀ R c ε restore,
      Δ.inc w.1.probe (fun i => w.1.port i ∘ j i) ≤ Asymptotic.const Z.U w.2 := by
  have ld := queue_loaded (Z := Z) (Δ := Δ) (R := R) (c := c) (ε := ε) new R₀ order all j sup
  have tap := dec Δ j ext R₀ ld
  have hd := Ctx.supplies_tap.mp tap
  intro w hw
  obtain ⟨a,_,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨r,k⟩,hr,rfl⟩ := List.mem_map.mp hw
  have hr₀ : r ∈ R₀ a := by
    obtain ⟨r',hr',hh⟩ := List.mem_flatMap.mp hr
    obtain ⟨_,_,heq⟩ := List.mem_map.mp hh
    have er : r' = r := congrArg Prod.fst heq
    rw [← er]
    exact hr'
  exact coordinate step he a (old a) (new a) (ex a) ext (ld a) hd r hr₀ (sep a r hr₀) k

end
end Erdos366.RestoreGate
