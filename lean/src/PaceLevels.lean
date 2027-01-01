import PaceMap

/-! In the chosen class, a is the old symmetric list, b the new one.
The auxiliary list comes from b and leaves with the restriction of a.
The same selector is allowed at pieces where some entries do not move. -/
namespace Global366.SlotEnergy.Component.Interlace
open Module Exterior Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
variable {K I V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {s : I → Prop}
  (v : Basis I K V) (w : Basis {i // s i} K W)
  (a b : I → ℕ) (k : ℕ)

def restrictList (s : I → Prop) (a : I → ℕ) (i : {i // s i}) := a i.val

theorem cut_mono (h : ∀ i, a i ≤ b i) : cut v a k ≤ cut v b k := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact (mem_cut v b k i).mpr (hi.trans (h i))

theorem map_inc :
    (cut w (restrictList s b) k).map (inc v w) ≤ cut v b k := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  rw [SetLike.mem_coe,mem_comap,inc_at,mem_cut]
  exact hj

theorem map_proj :
    (cut v a k).map (proj v w) = cut w (restrictList s a) k := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [SetLike.mem_coe,mem_comap]
    by_cases he : s i
    · rw [proj_at v w (⟨i,he⟩ : {i // s i}),mem_cut]
      exact hi
    · rw [proj_off v w i he]
      exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨v j.val,(mem_cut v a k _).mpr hj,proj_at v w j⟩

theorem comap_inc :
    (cut v a k).comap (inc v w) = cut w (restrictList s a) k := by
  apply le_antisymm
  · intro y hy
    rw [mem_comap,member] at hy
    rw [member]
    intro j hj
    exact hy j.val (by rwa [inc_coord])
  · exact map_le_iff_le_comap.mp (map_inc v w a k)

theorem increase_image (h : ∀ i, a i ≤ b i) (ho : ∀ i, ¬s i → b i = a i) :
    cut v a k ⊔ (cut w (restrictList s b) k).map (inc v w) = cut v b k := by
  refine le_antisymm (sup_le (cut_mono v a b k h) (map_inc v w b k)) ?_
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  by_cases hs : s i
  · apply (show (cut w (restrictList s b) k).map (inc v w) ≤ _ from le_sup_right)
    exact ⟨w ⟨i,hs⟩,(mem_cut w _ k _).mpr hi,inc_at v w ⟨i,hs⟩⟩
  · apply (show cut v a k ≤ _ from le_sup_left)
    exact (mem_cut v _ _ _).mpr (by rwa [← ho i hs])

theorem decrease_graph (h : ∀ i, b i ≤ a i) (ho : ∀ i, ¬s i → b i = a i) :
    cut v a k ⊓ (cut w (restrictList s b) k).comap (proj v w) = cut v b k := by
  apply le_antisymm
  · intro x hx
    rw [mem_inf] at hx
    obtain ⟨ha,hb⟩ := hx
    rw [member] at ha ⊢
    rw [mem_comap,member] at hb
    intro i hi
    by_cases hs : s i
    · exact hb ⟨i,hs⟩ (by rwa [proj_coord])
    · rw [ho i hs]
      exact ha i hi
  · exact le_inf (cut_mono v b a k h) (map_le_iff_le_comap.mp (map_proj v w b k).le)

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms increase_image
#print axioms decrease_graph
