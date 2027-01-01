import ForeignArch
import ForeignSink
import ForeignLevel

/-! Localization to connected components for the actual Galois partner graph.
Sorting two profiles which are ordered consistently on each component leaves
the sum of their two project archimedean energies unchanged. -/
namespace Global366.SlotEnergy.Component
open NumberField GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

def edge (g h : Aut E) := ∃ φ : E →+* ℂ, partner φ g = h
abbrev Region (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :=
  Quot (edge (E:=E))
def owner (g : Aut E) : Region E := Quot.mk _ g

theorem owner_partner (φ : E →+* ℂ) (g : Aut E) :
    owner (partner φ g) = owner g :=
  (Quot.sound (r:=edge) (show edge g (partner φ g) from ⟨φ,rfl⟩)).symm

/-- The ordering of the two rows can differ between components. -/
def OrderedByComponent (a b : Profile (Aut E)) : Prop :=
  ∀ C : Region E,
    (∀ g, owner g = C → ∀ u, a g u ≤ b g u) ∨
    (∀ g, owner g = C → ∀ u, b g u ≤ a g u)

def lower (a b : Profile (Aut E)) : Profile (Aut E) :=
  fun g u => min (a g u) (b g u)
def upper (a b : Profile (Aut E)) : Profile (Aut E) :=
  fun g u => max (a g u) (b g u)

theorem sortedEmbedding {a b : Profile (Aut E)} (h : OrderedByComponent a b)
    (N : ℕ) (z : ℕ → ℝ) (φ : E →+* ℂ) :
    archEmbedding N z (lower a b) φ + archEmbedding N z (upper a b) φ =
    archEmbedding N z a φ + archEmbedding N z b φ := by
  unfold archEmbedding
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rcases h (owner g) with h | h
  · have hs (x : Aut E) (hx : owner x = owner g) :
        gridValues z (lower a b) x = gridValues z a x ∧
        gridValues z (upper a b) x = gridValues z b x := by
      constructor <;> funext i <;>
        simp only [gridValues,lower,upper,min_eq_left (h x hx _),max_eq_right (h x hx _)]
    rw [(hs g rfl).1,(hs g rfl).2,(hs _ (owner_partner φ g)).1,(hs _ (owner_partner φ g)).2]
  · have hs (x : Aut E) (hx : owner x = owner g) :
        gridValues z (lower a b) x = gridValues z b x ∧
        gridValues z (upper a b) x = gridValues z a x := by
      constructor <;> funext i <;>
        simp only [gridValues,lower,upper,min_eq_right (h x hx _),max_eq_left (h x hx _)]
    rw [(hs g rfl).1,(hs g rfl).2,(hs _ (owner_partner φ g)).1,(hs _ (owner_partner φ g)).2,
      add_comm]

theorem sortedArch {a b : Profile (Aut E)} (h : OrderedByComponent a b) (D : Mesh) :
    D.A (lower a b) + D.A (upper a b) = D.A a + D.A b := by
  unfold Mesh.A archGrid
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  exact congrArg (· / (Module.finrank ℚ E : ℝ))
    (sum_congr rfl fun φ _ => sortedEmbedding h D.N D.z φ)

def keep (c : Region E) (q : Profile (Aut E)) : Profile (Aut E) :=
  fun g u => if owner g = c then q g u else 0
def away (c : Region E) (q : Profile (Aut E)) : Profile (Aut E) :=
  fun g u => if owner g = c then 0 else q g u

/-- The extra source comparison gives the required restricted line.
The cap need only dominate the requested orders on the selected component. -/
theorem localSource (c : Region E) (q cap : Profile (Aut E))
    (h : ∀ g, owner g = c → ∀ u, q g u ≤ cap g u) (D : Mesh) :
    lower q (keep c cap) = keep c q ∧
    D.A (keep c q) + D.A (upper q (keep c cap)) = D.A q + D.A (keep c cap) := by
  have h1 : OrderedByComponent q (keep c cap) := by
    intro C
    by_cases hc : C = c
    · subst C
      left
      intro g hg u
      simpa only [keep,ite_eq_left hg] using h g hg u
    · right
      intro g hg u
      simp [keep,hg,hc]
  have he : lower q (keep c cap) = keep c q := by
    funext g u
    by_cases hg : owner g = c
    · simp [lower,keep,hg,min_eq_left (h g hg u)]
    · simp [lower,keep,hg]
  exact ⟨he,by rw [← he]; exact sortedArch h1 D⟩

/-- The extra sink comparison puts the missing orders on the other
components. The zero line is kept explicitly. -/
theorem localSink (c : Region E) (q : Profile (Aut E)) (D : Mesh) :
    lower (keep c q) (away c q) = (fun _ _ => 0) ∧
    upper (keep c q) (away c q) = q ∧
    D.A (fun (_ : Aut E) _ => 0) + D.A q = D.A (keep c q) + D.A (away c q) := by
  have h : OrderedByComponent (keep c q) (away c q) := by
    intro C
    by_cases hc : C = c
    · right; intro g hg u; simp [keep,away,hg,hc]
    · left; intro g hg u; simp [keep,away,hg,hc]
  have hl : lower (keep c q) (away c q) = (fun _ _ => 0) := by
    funext g u
    by_cases hg : owner g = c <;> simp [lower,keep,away,hg]
  have hu : upper (keep c q) (away c q) = q := by
    funext g u
    by_cases hg : owner g = c <;> simp [upper,keep,away,hg]
  have hh := sortedArch h D
  rw [hl,hu] at hh
  exact ⟨hl,hu,hh⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.owner_partner
#print axioms Global366.SlotEnergy.Component.sortedArch
#print axioms Global366.SlotEnergy.Component.localSource
#print axioms Global366.SlotEnergy.Component.localSink
