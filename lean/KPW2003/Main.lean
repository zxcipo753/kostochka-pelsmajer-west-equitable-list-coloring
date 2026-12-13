module

public import KPW2003.GlobalClosure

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

end KPW2003
