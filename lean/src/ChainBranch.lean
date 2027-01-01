import ChainSink

/-! Two source comparisons, one selected-coordinate exchange, and
three sinks of arbitrary common length. Each surplus line gets its
own fresh packet inputs. There is no hypothesis on their orders. -/
namespace Global366.SlotEnergy.Component.Chain
open TwoLines
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000

abbrev Lines (t : ℕ) := Fin (3*t+4)
def v (t : ℕ) : Lines t := ⟨0,by omega⟩
def lo (t : ℕ) : Lines t := ⟨t+2,by omega⟩
def hi (t : ℕ) : Lines t := ⟨2*t+3,by omega⟩
def w (t : ℕ) (up : Bool) : Lines t :=
  ⟨if up then t+1 else 1,by split <;> omega⟩
def bnd (t : ℕ) (up : Bool) : Lines t :=
  ⟨if up then t else 0,by split <;> omega⟩
def aux (t : ℕ) (up : Bool) : Lines t :=
  ⟨if up then 0 else 1,by split <;> omega⟩
def keep (t : ℕ) (up : Bool) : Lines t := if up then w t up else v t

def branch (t : ℕ) (up : Bool) : List (Act (Lines t)) :=
  ⟨w t up,hi t,⟨2*t+2,by omega⟩,.scalar⟩ ::
  ⟨w t up,lo t,⟨t+1,by omega⟩,.scalar⟩ ::
  ⟨v t,w t up,bnd t up,if up then .increase else .decrease⟩ ::
  (sink (hi t) t (by simp only [hi]; omega) ++
   (sink (lo t) t (by simp only [lo]; omega) ++
    sink (aux t up) t (by cases up <;> simp [aux] <;> omega)))

theorem branch_valid (t : ℕ) (up : Bool) : Valid [] (branch t up) := by
  unfold branch
  rw [Valid,Valid,Valid]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve
    | cases up <;> simp [Along,hi,lo,v,w,bnd,Fin.lt_def,Fin.le_def] <;> omega
  apply sink_valid
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl <;> cases up <;> simp [hi,bnd] <;> omega
  intro l₁ h₁
  apply sink_valid
  · intro d hd
    rcases h₁ d hd with hm|hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl <;> cases up <;> simp [lo,bnd] <;> omega
    · simp only [hi,lo] at hh ⊢
      omega
  intro l₂ h₂
  rw [← List.append_nil (sink _ _ _)]
  apply sink_valid
  · intro d hd
    rcases h₂ d hd with hm|hh
    · rcases h₁ d hm with hmem|ht
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
        rcases hmem with rfl|rfl|rfl <;> cases up <;> simp [aux,bnd] <;> omega
      · cases up <;> simp [hi,aux] at ht ⊢ <;> omega
    · cases up <;> simp [lo,aux] at hh ⊢ <;> omega
  exact fun _ _ => True.intro

theorem branch_cert {K : Type} [Field K] (σ : K →+* ℂ)
    (t : ℕ) (up : Bool) (q : Lines t → ℕ) :
    Nonempty (Cert (full K (branch t up)) q (orders q (branch t up)) σ) := by
  obtain ⟨D,_⟩ := certificate σ q _ (branch_valid t up)
  exact ⟨D⟩

end
end Global366.SlotEnergy.Component.Chain
open Global366.SlotEnergy.Component.Chain
#print axioms branch_valid
#print axioms branch_cert
