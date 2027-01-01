import CW11Read

namespace Erdos366.DigitLifts

/- Adapted from restore711/CN11Coordinate.lean, 1–73. -/
noncomputable section
open Erdos366.RestoreGate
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

open Erdos366.FreshGate

/-- A cost bound on one old request in every extension carrying the enlarged list. -/
theorem recover_one {m : β → Multiplier E} {M : ℝ}
    (step : Step v κ G R c ε M m) (he : 0 ≤ ε)
    (a : K) (old : LeafData E G tag Γ)
    (new : LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : Enlarged m a old new)
    {j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ext : (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j)
    {R₀ : List (Entry β E)}
    (ld : Loaded Z (incl v) new.L tag c ε (R₀ ++ R) Δ (fun i => new.f i ∘ j i))
    (digit : Δ.At (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
      (fun _ => up (marker G)) (fun i w => (j i w).2))
    (r : Entry β E) (hr : r ∈ R₀) (sep : Earlier G M c ε r)
    (k : Fin (batch G)) :
    Δ.inc (raw (windowAt Z tag c ε (r,k)))
      (fun i w => readRaw Z (incl v) old.L (r,k) i (old.f i (j i w).1)) ≤
      Asymptotic.const Z.U (fee p G R tag ε r) := by
  obtain ⟨sp,hm,hk,hc,_,gen,_⟩ := step
  let F := zeroDigits Z.series K (batch G) tag (fun l => Residue (m l))
  let j₀ := fun i w => (j i w).1
  have e : Γ.Ext Δ j₀ := (Γ.prod_ext_left F).trans ext
  have orig := sample_base old j₀ e r k
  have nw := letter new ext r.leaf
  let _ := new.fin
  have hy := piece (t := r.height) hc ld r (List.mem_append_left _ hr) le_rfl k nw.1 nw.2
  let g := RingOfIntegers.mapRingHom r.aut.toRingHom
  let b := g (m r.leaf).value
  have hn : b ≠ 0 := conjugate_ne _ _
  have hd := Internal.World.generic_at (Γ := Δ)
    (X := fun _ => Box K (batch G) (fun l => Residue (m l)))
    (x := fun i w => (j i w).2) digit
  have dt := hd.map (Y := fun _ => 𝓞 E)
    (fun _ w => g (boundedDigit (m r.leaf) (w a r.leaf k)))
  refine sample_cost hc he old j₀ e r k (loss_range v.resPrime.prop G R r).1 ?_
  refine undo hn (band_ok hc ε r) sep.1 (fun _ hu =>
    slope sp (gen r.leaf) hm hk r.aut (sep.2 _ hu)) orig.1 orig.2 hy ?_
  refine dt.congr (Eventually.of_forall fun i => funext fun w => ?_)
  let z := j i (Internal.World.generic Δ i w)
  change g (boundedDigit (m r.leaf) (z.2 a r.leaf k)) =
    g ((new.f i z r.leaf).val k) - g (m r.leaf).value * g ((old.f i z.1 r.leaf).val k)
  rw [ex.2.2,map_add,map_mul,add_sub_cancel_left]

end

/- Adapted from restore711/CN11Paid.lean, 1–62. -/
noncomputable section
open Erdos366.RestoreGate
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
theorem recover_each {m : β → Multiplier E} {M : ℝ}
    (step : Step v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Enlarged m a (old a) (new a))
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
  exact recover_one step he a (old a) (new a) (ex a) ext (ld a) hd r hr₀ (sep a r hr₀) k

end

/- Adapted from restore711/CN11Bound.lean, 1–30, 57–83. -/
noncomputable section
open Erdos366.RestoreGate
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


theorem recover_list {m : β → Multiplier E} {M A : ℝ} {n : ℕ}
    (rate : (G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) ≤ 1/(G:ℝ)^A)
    (step : Step v κ G R c ε M m) (he : 0 ≤ ε)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Enlarged m a (old a) (new a))
    (dec : Decodes Z Γ K G tag m new R c ε) :
    Restores Z Γ K G tag m old new R c ε M n A := by
  intro Q _ _ Δ j ext R₀ sep order all q contains restore l extra
  have lo : 0 ≤ extra := sub_nonneg.mpr (append_lower q l Δ j)
  have hi : extra ≤ Asymptotic.const Z.U (charge p G tag ε R₀ R restore) := by
    refine sub_le_iff_le_add'.mpr ?_
    have h := after_bound q (menu Z m old R₀ R c ε restore) Δ j
    rw [requests_eq,Erdos366.RestoreGate.total] at h
    refine h ?_
    intro D _ _ Ξ k e sup
    refine recover_each (Z := Z) step he old new ex dec (ext.trans e) R₀ sep order all restore ?_
    exact fun b hb => sup b (contains b hb)
  refine ⟨lo,hi,?_,?_⟩
  · intro disjoint
    rw [charge_zero p G tag ε R₀ R restore disjoint,map_zero] at hi
    exact le_antisymm hi lo
  · intro ω hw growth
    exact hi.trans (Asymptotic.const_le.mpr
      (negligible v.resPrime.property hw he growth rate R restore))

end

end Erdos366.DigitLifts
