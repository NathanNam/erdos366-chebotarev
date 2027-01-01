import SK1495Paired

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


open Erdos366.TwoCuts Erdos366.CascadeGate Erdos366.QuotientTerm
open Erdos366.BaseChange Erdos366.PacketFamily Erdos366.SourceCost
open Erdos366.PacketCosts Erdos366.RingGate Erdos366.ShadowField
set_option maxRecDepth 18500

variable {β K J X Y : Type} {A : Env X} {B : Env Y}
  {I : Sector} {t : Tree β Unit} {δ : 𝓞 E} {j : Y → X} {b : Family Y}

omit [IsGalois ℚ E] in
theorem independentIndex1504 [Fintype β] {tag : β → Sector}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A} (e : J ≃ K) (hd : Independent ds) :
    Independent (ds ∘ e) := by
  refine ⟨(Equiv.piCongrLeft' (fun k => ∀ l, ↥((ds k).L l)) e.symm).bijective.comp hd.1, ?_⟩
  intro I u v h
  apply hd.2 I u v
  intro k
  obtain ⟨i,rfl⟩ := e.surjective k
  exact h i

theorem outIndex1504 {R ι : Type} [Ring R] {f : Vec ι ≃+ R}
    {g : K → Y → Vec ι} {u : Y → K → R} (e : J ≃ K) (hu : u = outputs f g) :
    (fun y i => u y (e i)) = outputs f (g ∘ e) := by
  subst u
  rfl

variable [Fintype K] [Fintype J] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

omit [IsGalois ℚ E] in
theorem builtIndex1504 {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]
    {T H : ℝ} {f : Vec ι ≃+ R} {g : K → β → X → Vec ι}
    {a : K → β → ℝ} {z : K → Y → Vec ι} (e : J ≃ K)
    (h : BuiltOn E A f I T H t g a Finset.univ B j b z) :
    BuiltOn E A f I T H t (g ∘ e) (a ∘ e) Finset.univ B j b (z ∘ e) := by
  refine ⟨h.1, h.2.1, ?_, fun i _ => h.2.2.2.1 (e i) (Finset.mem_univ _), ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_congr e] using h.2.2.1
  intro v κ L
  obtain ⟨r,s⟩ := h.2.2.2.2 L
  refine ⟨?_, fun i _ => s (e i) (Finset.mem_univ _)⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_congr e] using r

set_option maxHeartbeats 550000
omit [IsGalois ℚ E] in
theorem formedIndex1504 [Fintype β] {tag : β → Sector}
    {ds : K → Erdos366.TwoCuts.Leaves E G tag A} {z : Y → K → Extension (batch G) δ}
    (e : J ≃ K) (h : Formed ds δ I t B j b z) :
    Formed (ds ∘ e) δ I t B j b (fun y i => z y (e i)) := by
  obtain ⟨a,g,hg,hz⟩ := h
  have ho := outIndex1504 e hz
  have hb := builtIndex1504 e hg
  refine ⟨a ∘ e, g ∘ e, ?_, ho⟩
  have hl : (fun i => leaf_map ((ds ∘ e) i)) = (fun k => leaf_map (ds k)) ∘ e := rfl
  rw [hl]
  exact hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.independentIndex1504
#print axioms Erdos366.Skeleton.Neutral.outIndex1504
#print axioms Erdos366.Skeleton.Neutral.builtIndex1504
#print axioms Erdos366.Skeleton.Neutral.formedIndex1504
