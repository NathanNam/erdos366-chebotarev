import CM11Step
import CM11Append
namespace Erdos366.SplitDigits
noncomputable section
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
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

open Erdos366.ReadingGate

/-- All the actual window requests, in packet order. -/
def schedule (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx Z.series P}
    {G : ℕ} {tag : β → Sector} (new : K → LeafData E G tag Γ)
    (c : β → ℝ) (ε : ℝ) (R₀ : K → List (Entry β E)) (R : List (Entry β E))
    (order : List K) : List (Request Z.series P) :=
  order.flatMap fun a =>
    (requests Z (incl v) (new a).L tag c ε (R₀ a ++ R)).map (along (new a).f)

/-- This exact equality holds on the initial union or after passing
to either of the backgrounds in the cost comparison. -/
def NoExtra (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (K : Type) [Fintype K] (G : ℕ)
    (tag : β → Sector) (m : β → Multiplier E)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (R : List (Entry β E)) (c : β → ℝ) (ε : ℝ) :=
  ∀ {Q : Z.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx Z.series Q) (j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))),
    (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j →
    ∀ (R₀ : K → List (Entry β E)) (order : List K), (∀ a, a ∈ order) →
    let q := schedule Z new c ε R₀ R order
    let b := observeDigits Z.series K (batch G) (fun l => Residue (m l)) (marker G)
    sequential (q ++ [along (fun _ => Prod.snd) b]) Δ j = sequential q Δ j

theorem no_extra {m : β → Multiplier E}
    {new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l))))}
    (dec : Decodes Z Γ K G tag m new R c ε) :
    NoExtra Z Γ K G tag m new R c ε := by
  intro Q _ _ Δ j ext R₀ order all q b
  refine free_after q (along (fun _ => Prod.snd) b) Δ j ?_
  intro D _ _ Ξ k h sup
  refine dec Ξ (fun i => j i ∘ k i) (ext.trans h) R₀ ?_
  intro a r hr n
  let x := (r,n)
  have hx : x ∈ expand (batch G) (R₀ a ++ R) :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨n,List.mem_finRange _,rfl⟩⟩
  let f := Erdos366.RegisterGate.ticket (I := fun z : Entry β E × Fin (batch G) => tag z.1.leaf)
    (windowAt Z tag c ε) (readRaw Z (incl v) (new a).L)
  have hf : f x ∈ requests Z (incl v) (new a).L tag c ε (R₀ a ++ R) :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  have hb : along (new a).f (f x) ∈ q :=
    List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr
      ⟨f x,hf,rfl⟩⟩
  exact sup (along (new a).f (f x)) hb

end
end Erdos366.SplitDigits
