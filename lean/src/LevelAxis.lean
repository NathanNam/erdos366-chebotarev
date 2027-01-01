import SupplyEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

/-- A pair of inverse values indexes a whole cyclotomic cluster. -/
def key (T : Slots K M) (g : Aut K) : Set K :=
  {g.symm T.root, (g.symm T.root)⁻¹}

def place (T : Slots K M) (g : Aut K) := (station_for T g).choose

theorem place_T (T : Slots K M) (g : Aut K) : (place T g).T = T :=
  (station_for T g).choose_spec.1

theorem center (T : Slots K M) (g : Aut K) : (place T g).side g true :=
  (station_for T g).choose_spec.2

theorem origin (T : Slots K M) (g : Aut K) : (place T g).w = g.symm T.root := by
  apply g.injective
  rw [tag_power,show (place T g).tag g = 1 from center T g,place_T,pow_one]
  exact (g.apply_symm_apply _).symm

theorem in_cluster (T : Slots K M) (g h : Aut K) :
    (∃ b, (place T h).side g b) ↔ key T g = key T h := by
  rw [← selected,cluster,origin,place_T]
  have a : g (h.symm T.root) = T.root ↔ h.symm T.root = g.symm T.root :=
    g.eq_symm_apply.symm
  have b : g (h.symm T.root) = T.root⁻¹ ↔ h.symm T.root = (g.symm T.root)⁻¹ := by
    rw [← g.eq_symm_apply,map_inv₀]
  rw [a,b]
  constructor
  · rintro (h1|h1)
    · simp [key,h1]
    · ext x
      simp only [key,h1,inv_inv,Set.mem_insert_iff,Set.mem_singleton_iff,or_comm]
  · intro hk
    have hm : h.symm T.root ∈ key T g := by rw [hk]; simp [key]
    simpa only [key,Set.mem_insert_iff,Set.mem_singleton_iff] using hm

abbrev Axis (T : Slots K M) := Set.range (key T)
def axis (T : Slots K M) (g : Aut K) : Axis T := ⟨key T g,g,rfl⟩
def rep {T : Slots K M} (c : Axis T) := c.property.choose

theorem axis_rep {T : Slots K M} (c : Axis T) : axis T (rep c) = c :=
  Subtype.ext c.property.choose_spec

theorem axis_on (T : Slots K M) (c : Axis T) (g : Aut K) :
    (∃ b, (place T (rep c)).side g b) ↔ axis T g = c := by
  rw [in_cluster,show key T (rep c) = c.val from c.property.choose_spec]
  change (axis T g).val = c.val ↔ _
  rw [Subtype.ext_iff]

theorem axis_count (T : Slots K M) :
    Fintype.card (Axis T) ≤ Fintype.card (Aut K) :=
  Fintype.card_le_of_surjective (axis T) (fun c => ⟨rep c,axis_rep c⟩)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms in_cluster
#print axioms axis_on
#print axioms axis_count
