import CM11Tuple
import CM11Scale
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
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

/-- Count the distinct automorphisms at a leaf, not the number of markers. -/
def used (R : List (Entry β E)) (l : β) : Finset Gal(E/ℚ) :=
  (R.toFinset.filter (fun r => r.leaf = l)).image Entry.aut

/-- Data of the new markers needed for recovery. Logarithmic coverage
is only imposed for automorphisms actually used at this leaf. -/
def Step (v : FinPlace E) (κ : ℝ) (G : ℕ) (R : List (Entry β E))
    (c : β → ℝ) (ε M : ℝ) (m : β → Multiplier E) :=
  Split E v.resPrime.val ∧ 0 < M ∧ κ = M * Real.exp ((G:ℝ)/2) ∧
  (∀ l, 0 < c l) ∧
  (∀ r ∈ R, marker G ≤ r.height ∧ ∀ u ∈ bandOf c ε r, u ≤ M) ∧
  (∀ l, Generates (over v) (used R l) (m l)) ∧
  ∀ l, ∀ g ∈ used R l, LogPeriod v.resPrime.val
    (matching R l g (marker G)) c ε

theorem split_card {s : Finset Gal(E/ℚ)} {m : Multiplier E}
    (sp : Split E p) (gen : Generates (over v) s m) :
    Real.log (Fintype.card (Residue m)) = s.card * Real.log p := by
  rw [size sp gen, Nat.cast_pow, Real.log_pow]

/-- Supply in every extension of the base carrying the enlarged list.
No hypothesis asks for a residue observation. -/
def Decodes (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (K : Type) [Fintype K] (G : ℕ)
    (tag : β → Sector) (m : β → Multiplier E)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (R : List (Entry β E)) (c : β → ℝ) (ε : ℝ) :=
  ∀ {Q : Z.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx Z.series Q) (j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))),
    (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j →
    ∀ R₀ : K → List (Entry β E),
    (∀ a, Loaded Z (incl v) (new a).L tag c ε (R₀ a ++ R) Δ (fun i => (new a).f i ∘ j i)) →
    let b := observeDigits Z.series K (batch G) (fun l => Residue (m l)) (marker G)
    Δ.Supplies b.probe (fun i => b.port i ∘ Prod.snd ∘ j i)

theorem from_step {m : β → Multiplier E} {M : ℝ}
    (small : M * marker G < M * Real.exp ((G:ℝ)/2) * Real.log p)
    (hyp : Step v κ G R c ε M m)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Expanded m a (old a) (new a)) :
    Decodes Z Γ K G tag m new R c ε := by
  obtain ⟨sp,hm,hk,hc,top,gen,covers⟩ := hyp
  have pos : 0 ≤ κ := by rw [hk]; positivity
  rw [← hk] at small
  intro Q _ _ Δ j ext R₀ loaded
  apply tuple_tap (R := R) (ε := ε) sp pos hc gen _ old new ex ext
  · exact fun a r hr k => loaded a r (List.mem_append_right _ hr) k
  · intro l g hg
    refine ⟨to_cover v.resPrime.prop hc (covers l g hg),?_⟩
    intro u hu
    obtain ⟨r,hr,hband⟩ := Set.mem_iUnion₂.mp hu
    have hr' := List.mem_toFinset.mp (Finset.mem_filter.mp hr).1
    have nonneg : 0 ≤ marker G := by unfold marker; positivity
    exact (mul_le_mul_of_nonneg_right ((top r hr').2 u hband) nonneg).trans small.le

end
end Erdos366.SplitDigits
