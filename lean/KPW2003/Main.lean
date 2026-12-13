module

public import KPW2003.GlobalClosure
public import KPW2003.ManuscriptClosure
public import KPW2003.Section7Obstructions

@[expose] public section

namespace KPW2003

theorem kpw_equitable_list_coloring : SpecGate.kpw_equitable_list_coloring :=
  by
    apply of_frame
    intro V C _ _ F
    exact Census.close F

theorem hajnal_szemeredi_theorem : SpecGate.hajnal_szemeredi_theorem :=
  hs

theorem hall_marriage_theorem : SpecGate.hall_marriage_theorem :=
  by
    intro X Y _ _ _ N
    exact hall N

theorem small_capacities_theorem : SpecGate.small_capacities_theorem :=
  small

theorem dominator_forest_theorem : SpecGate.dominator_forest_theorem :=
  Dominator.build

theorem prefix_tail_decomposition_theorem : SpecGate.prefix_tail_decomposition_theorem :=
  Tree.build

theorem weighted_partial_cover_bound : SpecGate.weighted_partial_cover_bound :=
  Cover.build

theorem unified_shortfall_closure : SpecGate.unified_shortfall_closure :=
  ⟨Shortfall.bound, Census.manuscript_coloring⟩

theorem section7_obstructions : SpecGate.section7_obstructions :=
  Example.build

end KPW2003
