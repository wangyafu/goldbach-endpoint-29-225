# T12 的 Lean 4 形式化状态

## B1（29/225）最终验收

2026 年 12 月 5 日 23:21:23（北京时间），Colab 的无参数端点、B1 默认构建和冻结 T12 默认构建全部通过。远端从锁定源码和公开 Mathlib 预编译缓存开始构建，修复后复用同一次 Colab 运行生成的模块。Mac 的 B1 构建已停止。

| 核验项 | Colab 结果 |
| --- | --- |
| `GoldbachT12.B1.endpoint_29_225 : Endpoint.SumEndpoint (29 / 225)` | 定向构建通过，12,347 个 Lake 任务 |
| B1 默认 `lake build` | 通过，12,351 个 Lake 任务 |
| 冻结 T12 默认 `lake build` | 通过，3,692 个 Lake 任务 |
| 端点 `#print axioms` | `[propext, Classical.choice, Quot.sound]` |
| 端点传递证明路径 | 两次通过，共遍历 255,842 个声明，核对实际 GRH、DS6 证书及端点引理的来源 |
| B1 全库传递公理审计 | 通过，覆盖 100 个含声明的模块和 1,164 个声明，公理集限于三项标准公理 |
| 源码与冻结校验 | 扫描 211 个 Lean 源文件，检查未证占位和自定义公理。冻结的 110 个文件 SHA-256 全部吻合 |

端点审计按展开后的类型核对少表示和计数、经典例外计数，以及随 $X$ 增长的阶数 $k$ 下两条遗传加性能量估计。整个二倍区间的对数指数为 $C+11k$，下四分区间为 $C+10k$。B1 默认入口已导入该端点。远端监控记录了全部 3,684 个项目模块产物，其中 B1 98 个、紧凑 GRH 795 个、上游 Goldbach 2,118 个、发布库 481 个、上游桥接 73 个、PNT 6 个、T12 113 个。该分组包含三个 B1 共享模块在 T12 路径下。

Google Drive 已回读验收版源码及 B1 与 T12 的 Linux 项目产物，并复核 SHA-256。 [验收日志](https://drive.google.com/file/d/1bLDQ6VU8XOdIPwDA3qrDhj0FAWmw9Hqz/view) · [源码和完整日志](https://drive.google.com/file/d/1Tk4uS8S8UPVGhrpNe3IvlHQ04o_PXSb-/view) · [B1 与 T12 项目产物](https://drive.google.com/file/d/1M1TC8m9BePyptUDlnvu5xGTKQjU1crtj/view) · [SHA-256 清单](https://drive.google.com/file/d/1I5UmxGjKF23d2OHQvoectZItn2VOBkbN/view) · [构建文件夹](https://drive.google.com/drive/folders/1JZkG5xEd2aZNqcpBxILWCQ632ajnepty)

2026 年 12 月 6 日，紧凑 GRH 和 Goldbach 支撑依赖的完整 Linux 缓存由 Colab 直传 Google Drive。四份最终归档的大小和 Drive 返回的 SHA-256 全部与 Colab 清单吻合。 [紧凑 GRH 缓存](https://drive.google.com/file/d/1lWO8WmkrP7X1prIyZ0XX5tYBVza8_Z4t/view) · [Goldbach 支撑依赖缓存](https://drive.google.com/file/d/1TdBR701MgRwXpdEigMbx_VWKoL3_hIs-/view) · [上游缓存校验记录](https://drive.google.com/file/d/13vHiloSmNbYDG7y-8qGMZfqHFnFpff15/view)

<details>
<summary>验收前的开发记录</summary>

### Colab 冷编译

2026 年 12 月 5 日，B1 已在 Colab 的 `lean-probe` 运行时开始 Linux 冷编译。输入为本工程源码、锁定的上游源码和公开 Mathlib 缓存。源包清单核实只有源码与运行脚本。远端实际生成 B1、GRH 依赖和上游模块的构建产物后，已停止 Mac 上的 B1 构建与等待队列，并复核冻结的 110 个 Lean 源文件哈希。

远端按实际构建产物统计 3,684 个项目模块，每约 25 秒生成进度和日志末尾。Drive 文件夹已回读验证，里面有源码包、首批 12 个 Colab 生成的 Lean 模块产物和校验文件。自动同步要求同一 Colab 运行时挂载 `/content/drive`。全量构建和无参数端点的最终审计仍在进行。 [Google Drive 构建文件夹](https://drive.google.com/drive/folders/1JZkG5xEd2aZNqcpBxILWCQ632ajnepty)

`SumEndpointModel` 已将和线独立成模块。`l23_sum_energy` 和 `sum_endpoint_of_model` 已通过定向 Lake 构建与传递公理检查，给出同一少表示阈值下的经典例外计数、少表示和计数，以及全二倍区间与下四分区间的增长阶能量。两条推导仍需实际和线模型。边界截短的符号保存和积分收费引理 `boundaryCorrected_pointwise`、`boundaryCorrected_mean` 也已通过检查。

`upstream_drollModelInputs` 已用锁定上游完成四项 Droll 输入并通过传递公理检查。奇异级数下界、二次矩和锐主弧分别复用 `Goldbach.singularTrunc_ge_one`、`Goldbach.modelL2Bound` 和 `Goldbach.modelMajorArcBoundSharp`。连续窄 Farey 弧的步窗包络结合了两种模型的统一前缀估计、`Goldbach.sr_second_arc_of`、`Goldbach.PowerSavingRankRange.unit_expSum_le` 与有界变差分部求和。双方使用同一 Lean 与 Mathlib 版本。

| 本轮定理 | 定向 Lake 构建 | `#print axioms` |
| --- | --- | --- |
| `unitModel_prefix_narrow_large`、`unitModel_prefix_narrow` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `droll_step_center_envelope`、`upstream_drollModelInputs` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `exists_uniform_wall_separation` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sumQuarter_closed_anchor`、`fewSums_physical_le`、`exists_fewSums_centered_gap` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `typeI_strictEndpoint_square` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `narrowFareyChart`、`wideFareyChart` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `upstreamWideArc_spec`、`upstreamWideArc_height` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `measurePreserving_torusProjection`、`integral_liftCircleSet`、`liftCircleSet_partition` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `largeSide_integral_lift_le`、`probability_spectrum_budgets`、`set_spectrum_budgets`、`scaled_spectrum_threshold` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `variableThreshold_wideSet_to_narrowProbability`、`variableThreshold_prefixSet_to_narrowProbability` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `ds6_clipped_exponents` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `guardedTensorMean_lower` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `exists_guarded_boundary_mesh`、`signed_model_sum_lower` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `exists_inverse_nat_below`、`scaled_cutoff_lt_iff`、`scaled_knot_count` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `count_refinedCellChoices`、`count_refinedCellListChoices`、`sub_one_insertionSort` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sumQuarter_subset_zero_anchor`、`growthWindow_reanchor`、`energyLower_reanchor` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `l23_sum_energy_from_lower_quarter`、`sum_endpoint_of_lower_quarter_energy` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `finiteTransform_eq_of_support_le`、`physicalProduct_nat_convolution`、`physicalProduct_const_mul_left`、`exists_fewSums_fourierGap` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `finiteTransform_sum_mul`、`mixedIntegral_sum_mul_le_of_uniform`、`l23_energy_of_mixed_bounds` | 通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `finiteTransform_Icc_average`、`mixedIntegral_Icc_average_le`、`eventually_wholeCircle_of_coefficient_bound` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `expSum_const_mul`、`gridMean_const_mul`、`eventually_compact_low_of_grid_bounds` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `frozenMesh_coeff_sum_le`、`finiteTransform_freezing_split` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `meshCell_cover`、`finiteTransform_coe_sub_le`、`squareIntegral_mesh_cover`、`meshPoint_mem_stepWindow` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sampledWideFareyChart`、`sampledWideFareyChart_height_close`、`sampledFarey_low_square`、`sampledFarey_pointwise_envelope` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `finiteTransform_mesh_error_sq`、`finiteTransform_frontier_mesh_error`、`squareIntegral_stepWindow_sampled`、`sampled_stepWidth_le` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `droll_step_grid_envelope` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `grid_stepWindow_mass_exact` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `squareIntegral_stepWindow_of_comb_variance`、`finiteTransform_eq_frontier_expSum`、`squareIntegral_stepWindow_of_expSum_variance` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `farey_lowNarrow_height_eq`、`eventually_farey_lowSet_eq`、`eventually_compact_lowHeight_slack`、`squareIntegral_low_of_expSum_grid` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sum_factorLabels_cons`、`sum_factorLabels_two`、`sum_factorLabels_three`、`pairedPrimeBranch_originalWeight` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `outputLogWindow_holds`、`ratioLogWindow_holds` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `comparisonRatioWindows_holds`、`sum_comparisonRatioWindows`、`sum_pairedPrimeBranch_originalWeights` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `prefixScale_bounds`、`eventually_prefixSpectrum_mass`、`eventually_prefixSpectrum_height` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `prefixScale_logScale_le`、`eventually_prefixSpectrum_logBudget` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sum_sorted_prime_factorLabels`、`sum_singlePrimeBranch_originalWeight` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `singlePrimeBranch_productFreePart`、`singleCofactor_interval`、`eventually_singleFreeWeight_budget` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `ordinary_typeI_continuous`、`singleFree_typeIWindowSum` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_singleFree_pointwise`、`eventually_singleFree_square` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `pairedPrimeBranch_productFreePart`、`pairedPrefix_product_le` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_prefixScale_atTop`、`prefixScale_restore_saving`、`eventually_prefixScale_short`、`prefixScale_product_interval` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `squareIntegral_sum_mul_le`、`exists_endpoint29_parameters` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `squareIntegral_finiteTransform_le_support` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `productSieve_eq_sum_prefixFactors`、`singlePrefixFactor_norm_le_one`、`prefixIndices_card` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `sum_threeFactors_of_support`、`sum_threeFactors_dyadic`、`eventually_powerBound_log_saving` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_aggregateProductError`、`aggregateBranch_decomposition`、`CenteredSlice.toScaledPrimeSchur` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_schurCutoff`、`aggregateBranchRemainder_square` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `tupleProbability_scaled_budget`、`eventually_energy_of_row_mixed` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_mixedIntegral_of_roughBranches` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `squareIntegral_finiteTransform_eq_gridMean`、`squareIntegral_finiteTransform_le_gridMean`、`squareIntegral_finiteTransform_scale_eq_gridMean` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_centeredSlice_of_fourier_estimates` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |
| `eventually_spectrumWeight_calibration`、`eventually_squareIntegral_sum_add_le`、`squareIntegral_frozen_sum_add_le` | 定向构建通过 | `propext`、`Classical.choice`、`Quot.sound` |

B1 默认 Lake 构建在加入全圆界和锐截平均引理后复跑通过，共 8,884 个任务。该入口的传递公理审计覆盖 63 个 B1 模块、667 项本地声明，仅使用 `propext`、`Classical.choice`、`Quot.sound`。源码复查未发现 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`。T12 根入口的默认构建复跑通过，共 3,692 个任务，已有对 2,242 项原工程声明的传递公理复核。冻结的 109 个模块和根文件均通过 SHA-256 校验。

锁定提交的 DS6 证书有严格有理正余量。共同内移量的紧致性引理已验证，上游网格的专门化进入构建。DS6 上游构建使用独立的 Lake 配置覆盖，把 `VendorBridge` 已声明的根模块纳入 `globs`。GRH 的 `New.Data.DataExist` 子闭包已通过构建，已启动真实 `Main` 及 `GRHBridge` 的阶段构建，待内核审计实际零点定理 `LFunction_eq_zero_re`、`LFunction_ne_zero_of_half_lt_re`。可变阈值下的连续预算和 Farey 低弧转移均已通过定向构建。双光滑壳估计的实际接线已写入 `DS6WideCharts` 和 `DS6Spectrum`，正在等待上游依赖。截短后正余量、四个区间的实际比较、自由项的统一预算及无参数主定理 `endpoint_29_225` 尚待完成。 [B1 勘察与依赖对齐](B1_PLAN.md)

已将双侧的墙带收费落实到同一有限张量估计。`DS6ClippedGrid`、`DS6ClippedTable`、`DS6ClippedScore`、`DS6ClippedMean` 和 `DS6WitnessClip` 的实际验证按依赖排队。对已完成的上游 Lake 设置文件使用 APFS 无损透明压缩，逐份比较字节，首次释放约 1.4 GiB。以同样方式压缩了 507 份已构建的 `.olean`，另外释放 702 MiB，保留原路径、内容和修改时间。已将锁定归档内 6,378 份 Lean 源码及工具链、构建配置文件逐个与当前摘取文件比较，内容一致。

`DS6ClippedPhysical`、`DS6ClosedQuarterModel`、`DS6CompactModel`、`DS6CompactGap` 已写出实际截短分支的逐点符号、素数对预算、闭下四分区间的模型下界及中心化系数差。已将实际系数差的构建排在截短证书之后。`DS6WholeCircle` 使用上游离散与本地连续 Parseval 等式接通全圆界，`DS6CompactLayers` 把同一组分解权重接到上游 `Pieces.rampWeight_layers`。两者在实际系数差之后排队。连续转移现已保留精确的格点采样宽度增量 `d/P`，并把采样误差的平方控制在归一化系数二次矩的常数倍。仍需将这些转移用于实际 DS6 整侧因子，完成锐截的统一自由谱估计，并将最终定理接通零点定理的证明。

多分支 Schur 估计使用同一个 L15 装配，将 L16 的停止矩形合并，并对所有分支的自由项总和施加谱界。统一的 L22 全圆误差、增长阶截断的对角预算，以及自由项与误差合并后的平方范数预算均通过定向构建。`DS6SharpMixed` 将这些界作用到实际锐截，再用斜坡的精确加权平均恢复物理比较所用的权重。`DS6CompactEnergy` 接到闭下四分区间的中心化系数差和已验证的能量、计数推导。`B1_Endpoint29_225` 已写出无参数入口，其声明、实际 DS6 分支及上游 GRH 的全量构建和传递公理审计仍待通过。

锐截混合积分的统一装配 `eventually_mixedIntegral_of_roughBranches` 已独立编译，包含增长窗口、元组谱质量、自由项加截断误差，以及缩放 L15 界的一次完整调用。`DS6SharpMixed` 现在以实际锐截的分解、系数界和自由谱界调用它。格点 Parseval 与 Haar 二次矩的等式、系数范数支配和常数缩放也已验证，并接入 DS6 的全圆界。实际分支的核验仍在上游依赖队列中。

`pairedFree_reindex` 和 `finiteTransform_pairedSieve_reindex` 已用锁定上游的三个原样因子分拆证明做独立预检，两条声明均只依赖三项标准公理。正式模块保留对锁定的 `Goldbach.DoubleSieve6PiecesFactorizations` 的导入，随上游构建验证。端点数值参数不等式也已独立通过 Lean 检查。

中心片装配统一了全圆与低弧二次矩、步长窗和振幅包络的常数。自由谱装配验证了概率权两种归一化的转换，以及简单列、配对列和冻结误差的积分合并。实际 `DS6CenteredSlices`、`DS6SharpSpectrum` 与 `DS6PairedSpectrum` 已调用这些已验证引理。截短网格的七条声明也已使用锁定上游原样的 `Grid`、`Grid.Valid`、`compactGrid` 定义和 `bin_eq_filter` 证明作独立预检，包括 Type I 与短素因子边界的严格正余量。`exists_ds6_mesh_cutoff_separation` 和 `exists_ds6_cutoff_clip` 用同一方法通过墙距和无标记盒的预检。实际完整证书构建仍在进行。

截短表的标签计数、系数拉回、实际截短网格上的评分等式、可测性和一致有界性，以及评分在未标记盒上的不变性，均已用锁定上游的原样网格、标签、评分和墙带定义通过独立预检。相关声明只使用三项标准公理。完整的有理证书余量和 `endpoint_29_225` 的直接构建与公理审计仍待上游构建完成。

`exists_guarded_boundary_mesh` 证明共同细化网格的两侧墙带收费严格小于证书留量。`signed_model_sum_lower` 证明闭下四分区间的有符号模型均值在扣除每行误差后仍给出 `margin / 10 * X`。两条已通过定向 Lake 构建，分别接入 `DS6ClippedMean` 和 `DS6ClosedQuarterModel`。闭下四分区间的格点重叠下界和带斜坡的模型误差求和也使用锁定的原样权函数作了独立预检，两条均只用三项标准公理。实际调用仍待相应上游模块构建。

最终组装已用有限 Fourier 权重作独立预检。精确的 \(29/225\) 指数从逐行混合积分界传入下四分区间能量，再由同一个少表示阈值推出两项计数和两种增长阶能量界。锐截行的两个额外数值条件也已通过 Lean 检查，涵盖谱阈值余量与次数不超过 8 的长除子预算。最终审计要求实际证明依赖的声明来自锁定的 GRH 和 DS6 证书模块，以及 Droll、L11、L15、L16、L20、L22 的接线模块。声明来源查询已在已构建的下四分区间推导上验证，覆盖 17,740 项传递依赖。

`DS6WholeEnvelope` 的中心化 Fourier 差等式和模型包络已用锁定的分支、权函数和正则性定义预检。实际代码调用已编译的 `upstream_drollModelInputs.stepCenterEnvelope`，并纳入预检发现的整型强制转换与逐项展开修正。两条预检声明均只依赖三项标准公理。

`DS6CompactLayers` 现在调用已编译的等权平均引理。傅里叶变换保留每层的 \(1/X\) 系数，绝对系数和恰为 1，故统一混合积分界在平均后保持原常数。`DS6WholeCircle` 现在以统一的系数界和逐行二次矩调用已编译的全圆估计，同时给出平方积分和与混合积分的界。锁定定义下的格点 Parseval 等式、锐截区间支撑和两条衔接均已通过独立预检。两处实际调用已列入最终证明路径审计。

`eventually_compact_low_of_grid_bounds` 已通过定向构建。它以全格 Parseval 提取系数二次矩，把高度 \(X^{1/60}\) 下的格点估计转到同一窄 Farey 图上高度 \(X^{1/120}\) 的连续低弧，并保留 \(X^{1-1/200}\) 的幂次。\(X^{1/120}+1\le X^{1/60}\) 给采样单元留出高度增量，采样误差由固定对数预算支付。实际 `DS6WholeLow` 已调用该引理，分支缩放和来自格点估计的衔接均通过独立预检。

`DS6WholeStep` 的实际分支从格点梳状方差转到连续步窗，预检使用锁定的斜坡步进权和 `StepVariance` 定义。复用傅里叶和与格点二次矩的常数缩放引理后，两条预检声明只依赖三项标准公理，窗误差保持 \(w+X^{-t}\)。

`DS6PairedSpectrum` 使用已编译的网格系数预算与冻结误差拆分。配对前缀的 \(X^\theta\) 和输出网格的 \(X^\xi\) 合成绝对系数和中的 \(X^{\theta+\xi}\)，平方积分按原预算支付两倍该指数。冻结值与误差的 Fourier 和等于原权重的 Fourier 变换。锁定定义下的网格参考点条件通过独立预检，锐截的单列和双列在各自的概率谱归一化下也通过联合估计预检。相关引理加入最终证明路径审计。

`DS6PrefixSpectrum` 的跨尺度拼接已通过独立预检。预检按上游双光滑盒的精确格点输入类型接入前缀高度、概率平方质量与跨度预算，再用 `prefixScale_restore_saving` 把节省带回原尺度。该预检声明仅依赖三项标准公理，真实盒估计的来源与调用仍由最终路径审计验证。

端点行使用窄图高度 \(X^{1/120}\)。实际配对盒经 `l11_l20_prefixSet_to_narrowProbability` 传递，它支持可变高度并调用 L20 的 `l20_squareIntegralTransfer`。同尺度专式 `l20_wideSet_to_narrowProbability` 的结论固定在窄图高度 \(X^{1/60}\)。单列调用 `typeI_squareIntegral_of_envelope`。增长阶能量使用 `l23_localEnergy` 的 `energy_of_comparison` 核心，把局部输入扩展到 DS6 的有限多分支，再调用原有的覆盖与计数定理。

按锁定上游的双光滑盒定义，`ds6PrefixBox_family`、`ds6PrefixBox_geometry`、`ds6PrefixBox_sum` 与 `circleBoxSum_coe_real` 已通过独立 Lean 检查。逐项 Fourier 等式显式验证了约化尺度的支撑和恢复频率时使用的整数乘积。冻结盒数界用任意有限矩形键集合复现了 `frozenPrefixBoxIndices_card`，保留 \(H^2\) 和三次对数因子。五条声明均只依赖三项标准公理。最终路径审计已加入实际前缀盒展开、盒数界以及 Type I 包络到平方积分的依赖检查。实际冻结盒模块仍随上游依赖构建验证。

锁定版 `Goldbach.DoubleSieve6MassCompute` 和 `Goldbach.DoubleSieve6MassList` 已提前构建。首批实际质量分片 `DoubleSieve6Data225MassD2Part01` 与 `DoubleSieve6Data225MassD3Part01` 也已通过构建，`massD2Chunk001_checked` 和 `massD3Chunk001_checked` 的公理审计均仅含 `propext`。52 个质量分片正在分批构建，构建完成后会核验其中 394 项核内检查的声明来源和传递公理。完整 DS6 有理证书仍需其余几何与收费检查以及最终汇总。

几何支路的锁定模块 `Goldbach.DoubleSieve6MassRuleCompute` 和全部 30 个求积规则分片已通过正式构建。130 条整数矩检查的定理来源与传递公理审计均通过，公理限于三项标准公理。解析支路的锁定模块 `Goldbach.DoubleSieve5LFunctionAuxInterp`、`Goldbach.LinnikDefs`、`Goldbach.DoubleSieve5LocalFourierAuxPush` 和 `Goldbach.Exceptional` 也已提前编译通过。`interpolate_logDeriv` 的实参定理审计仅含三项标准公理。几何汇总与收费表仍等待主构建中的共享依赖。

`DS6CompactGap` 的物理卷积与模型值等式已用锁定的分支和卷积定义独立预检。闭下四分区间的偶数端点、左右行方向、截断 Fourier 支撑和负系数间隙的拼接均通过 Lean 检查，两个预检声明只依赖三项标准公理。实际压缩证书的定理调用仍随上游构建验证。

按 `B1_Endpoint29_225` 的实际导入闭包和 Lake 产物哈希统计，当前 `grh-compact` 已生成 545/795 个模块产物，上游 `Goldbach` 依赖还有约 2,000 个模块待生成产物。剩余模块以六、七维 DS6 几何、采样和收费分片为主。上游 `VERIFY.md` 报告该证书的个别模块达到约 11 GiB 内存峰值。本机对这一批的耗时仍待测量，最终验收时间以实际构建和审计为准。

最终验收已排在实际端点构建和首次证明审计之后。它会将端点纳入 B1 的默认入口，重跑 B1 与冻结 T12 的全量构建，复核冻结文件哈希和源码，再对同一个无参数端点核对完整结论、公理集及上下游声明来源。入口修改的成功门槛、重跑时的幂等性，以及发现未证声明时的退出行为均已作隔离测试。当前验收进程仍在等待首次端点审计通过。

</details>

## 暂停保留的 T12（3087/25000）

## 验收范围

工程固定使用 Lean `v4.33.1` 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。`lake exe cache get` 已确认 8,690 份缓存解包。本工程的默认构建不引入 `goldbach-frontier` 或 `grh-compact`。

Phase 0 和 Phase 1 已完成。Phase 2 的七阶段比较、末端收费、能量和计数推导已编译。`t12_endpoint` 和 `t12_endpoint_of_archive_intervals` 都给出 $t=3087/25000$ 的条件定理，结论包括少表示和、指定窗口内的少表示差、经典例外集和增长阶加性能量。新入口从归档区间的整数聚合条件导出比较核正均值。物理槽与谱估计仍通过显式结构传入。

| 阶段 | 入口模块与核验范围 |
| --- | --- |
| 0 | `Core` 定义宽、窄 Farey 图、概率权、大谱和元组计数能量。`Interfaces` 声明显式 Dirichlet 零点、谱估计和基础模型接口。 |
| 1 · L20 | `L20_ProbSpectrumCover` 证明几何舍入和有限集合大谱覆盖。逆对数阈值的覆盖数至多 $198L_Y^{2C+1}$。增长阶版本给出 $198Y^sL_Y^{2C+1}$，并有保持幂节省的积分转移。 |
| 1 · L15 | `L15_PrimeSchurClosure` 证明第 1 部分的素数短侧 Fejér–Schur 闭合，包括高行步窗积分和 $O(X/L)$ 混合积分界。共享的缩放版本接入 L23 阈值。 |
| 1 · L16 | `L16_PrimeStopping` 证明约数矩、第一停止素因子的精确拆分、分组矩形、模 (2N+1) 的离散 Fourier 展开、前缀界和截断容斥的全圆 $L^2$ 误差。 |
| 1 · L22 | `L22_ProductTruncation` 证明 Rankin 倾斜、Euler 乘积插值和统一长除子矩。乘积筛保留 L16 的停止矩形。矩界中的证明可用 $2^m$ 控制相应展开，得到同阶误差。 |
| 2 · 比较 | `T12_ComparisonKernel` 形式化 `R₀` 至 `R₇` 和非素数对的点态符号。`Comparison.Quantiles` 证明同序分位函数收费。`Comparison.ArchivedPrice` 用有理数重算归档值的最终不等式。 |
| 2 · 端点 | `L17_L23_EndpointMain` 由显式局部模型推出 L17 固定阶能量、L23 增长阶能量和 T12 计数。`Endpoint.BranchClosure` 与 `Endpoint.LocalEndpoint` 将同一自由项估计接入 L16、L22 和 L15。`Endpoint.PhysicalComparison` 证明从有限物理和或差的比较到中心化系数差。 |
| 2 · 谱转移 | `Endpoint.PrefixTransfer` 证明模前缀商权的归一化、平方质量、跨度和 Fourier 相位。`Endpoint.FareyTransfer` 证明窄图至宽图的高度包含。`Endpoint.PrefixPullback` 证明前缀拉回的约化高度、乘法保测与积分转移。`l11_l20_prefixSet_to_narrowProbability` 把商尺度的集合大谱界转回原尺度。 |
| 2 · 定价 | `Comparison.ArchiveInputs` 用七阶段有符号矩上下界和二进残差直方图推出初始均值与终端收费。`Comparison.CubatureError` 证明几何级数逐因子余项、有符号求积误差、节点向下取整误差和质量向外取整。 |
| 2 · 质量区间 | `Comparison.SimplexMoments` 证明精确单形矩。`Comparison.HomogeneousTail` 证明多变量总次数余项。`Comparison.ArchivedSimplexMass` 在有理数上选择求积阶、计算节点取整和向外取整，并将结果转入实数体积积分。`Comparison.ArchivedDegreeTwoPartition` 核验二因子区域的 38 格和总质量。 |

## T12 证书的已查与待证范围

只读参考的 `claims/T12/verify.py` 默认模式已运行。它检查基础列集的 504 个 Lichtman 型准入盒，最小严格余量 $10^{-6}$，两个有理 cap 为 (11714801/20000000) 和 (11466491/20000000)，并核对 1,691 个加权列，其中 15 列为新增。相关定价与逐项向外定价的净下界分别约为 8.58538480992 × 10⁻⁵ 和 8.48160862596 × 10⁻⁵。Lean 用 `norm_num` 检查归档分数都给出严格大于 $10^{-5}$ 的净余量。

Lean 另核验了 `Comparison.AdmissionColumns` 的 505 个实际使用的 Lichtman 型列，包括基础列集中的 504 个和额外使用的 1 个 L 列。`t12LM3Column_admits` 对每个标记分组的闭盒及 cap 以内的指数同时给出四条带余量的不等式。计算以整数编码分格，由 `decide` 和线性上界定理验证。列数据来自嵌入归档，归档输入与整个 T12 类型签名之间的对应仍待内核核验。

`Comparison.ArchiveSummary` 用归档的线性矩摘要重算初始均值，把终端残差向上取整到二次幂，并用 54 段同序耦合给出收费上界 `2.78 × 10⁻⁵`。在 `ArchiveIntervalInputs` 的逐签名质量区间、整数矩和边缘质量约束下，Lean 证明净余量严格大于 `7 × 10⁻⁵`。二进舍入放宽了原证书的精确终端收费，保留了足够的严格余量。

`archivedGrundmannMoller_moments` 经内核核验归档的全部 35 组求积规则。对积分坐标数 $n=1,\!\ldots,\!7$ 和阶数 $s=1,\!\ldots,\!5$，规则对总次数不超过 $2s+1$ 的所有多项式精确。有限计算只枚举排序指数，并用整数卷积跨层复用系数。Lean 证明了置换不变性、快速矩与直接有理矩相等，以及矩检查到多项式积分精确性的推导。 10 个规则计算模块使用已安装依赖逐个计时，耗时为 5.80 至 11.54 秒。依赖更新后的并行构建中，个别模块的墙钟耗时达到 29 秒。

`projectedSimplex_mass_enclosure` 把精确单形矩、总次数截断余项、有符号求积、节点取整和行列式换元合成实数质量区间。`archiveSimplexBoundsAt_sound` 核验归档的中点、相对宽度、求积阶数选择及两个整数端点。`integral_cells_outward` 允许单形在零测的仿射界面相交，并逐格相加质量区间。

`orderedTruncatedSlice_volume_real` 证明有序、总和为一且每个坐标至少为 $t$ 的 $k$ 因子切片，在前 $k-1$ 个坐标的投影下具有体积 $(1-kt)^{k-1}/(k!(k-1)!)$。证明用相邻坐标差构造三角线性换元，行列式为 $1/k!$。`orderedTruncatedSlice_mass_of_rational_cells` 把这个体积公式用于分格核验。给定有序单形顶点、两两交界的仿射超平面证据，以及有理体积总和相等，Lean 推出几乎处处覆盖并将逐格整数质量区间汇总为整个切片的积分界。

`degreeTwo_archive_rows` 用内核计算复核了二因子区域的 38 对归档端点。`degreeTwo_archive_mass` 证明相邻单形覆盖从 $3087/25000$ 到 $1/2$ 的完整有序二因子区域，且在 $10^{26}$ 质量刻度上的总积分整数区间为
`[195987836329688247864655824, 195988219349723402904300544]`。独立的 `degreeTwoSlice_archived_mass` 将其中 $[78817/200000,99/250]$ 一格直接用实数求积和整数取整核对。

归档 83,506 行的类型标签、分格与整数权聚合仍待整体核验。二因子计算证明了几何区域覆盖与质量，逐签名归集仍待接入。更高维还需从锁定网格提取并验证阈值切割、单形顶点、两两分隔超平面和相应质量数据。只读离线脚本已运行默认模式，完整 `--from-scratch` 重建待验证。 [锁定的证书目录](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/4824ce79dba1e714a50467412abaca049ce4b352/certificates)

## 上游实参与解析替换清单

| 当前入口 | 可迁移的上游对象 | 需要完成的证明 |
| --- | --- | --- |
| `DirichletGRHInput.zerosOnLine`、`.nonvanishingRightOfHalf` | `LFunction_eq_zero_re`、`LFunction_ne_zero_of_half_lt_re` | 两个上游命题展开后与字段相同。在独立上游构建层调用这两个定理构造记录，并审计生成的声明。通过兼容的已构建 `.olean` 引入 `Main` 的依赖闭包。 [Main.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/vendor/grh-compact/src/Main.lean) · [Statements.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/vendor/grh-compact/src/Statements.lean) |
| `DrollModelInputs.singularSeriesLower`、`.majorArc`、`.modelSecondMoment`、`.stepCenterEnvelope` | `Goldbach.GeneralTargets.singularTrunc_ge_one`、`Goldbach.ModelMajor.modelMajorArcBoundSharp`、`Goldbach.GeneralTargets.model_count_approx` | 对齐整数 Ramanujan 和、支撑和 (q) 的归一化、圆周指数与实数指数、分子模 (q) 约化，再迁移奇异级数下界和主弧估计。从模型权及步长分解补出所需二次矩和变差包络。 [GeneralModel.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/GeneralModel.lean) · [ModelMajor.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/ModelMajor.lean) |
| L03 → `CenteredSlot`，物理比较 → `LocalComparison.gap` | `GoldbachBridge.GRHTransfer.vonMangoldt_character_bound`、`Goldbach.DS7.guarded_modelLowerBound` 和 `guarded_wholeInputs` | 用零点接口和素数模型证明八次标号盒及锐截的子区间均值、单位余项、步窗平方范数、低弧节省和边界付费。证明和的四套槽以及差的反射槽具有足够卷积下界。把具体槽展开代入 `physical_gap_of_comparison`，并核验实际素数对的费用和全圆混合上界。 [GRHCharacterSum.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/vendor/bridge/GRHCharacterSum.lean) · [DoubleSieve7GapModel.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve7GapModel.lean) |
| L08 → `SpectralInputs.pascadiTwoFrequency` | `Goldbach.Kloosterman.sumInt_eq_exp`、`Goldbach.DS7.PublishedKloostermanBoundWith` | 先配平 Kloosterman 第二频率的 (R^{-1}) 扭曲及模数。再从 Pascadi 固定级别谱方均与迹公式建立连续、离散、全纯和例外谱的分项估计，保留 L08 的分离对角项、(U) 参数、双频和固定符号。上游 `PublishedKloostermanBoundWith` 本身是一个命题接口。 [Kloosterman.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/Kloosterman.lean) · [DoubleSieve7PublishedBound.lean](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/4824ce79dba1e714a50467412abaca049ce4b352/lean/Goldbach/DoubleSieve7PublishedBound.lean) |
| L09 与 L05 → `LocalComparison.freeSpectrum` | L08 双频估计和 Lichtman–Drappeau 定理 1.8 的显式接口 | L09 依次证明偏移缩短、低分母清除、保留壳单位提升和非退化项预算，并用 GRH 校验一个或两个素数短侧的扭曲条件。L05 需完成 Poisson 分解、光滑余量、非零余数和四条准入余量的代入。两支都要给出对冻结前缀统一的含阈值估计。 [Lichtman–Drappeau 论文 v1](https://arxiv.org/abs/2309.08522v1) |
| L11/L20 → `LocalComparison.freeSpectrum` | `l20_wideSet_to_narrowProbability`、`l11_l20_prefixSet_to_narrowProbability`、`rational_samples_square_le`、`integral_farey_envelope` | 宽窄图高度、模前缀除法和积分转移已证明。Type I 的点态包络到平方积分已接通。余下需取得实际 Type I 的点态包络、补出 L11 短频二次主化，以及证明实际冻结片数、伸缩余量和前缀数的总幂次预算。将 L05/L09 的集合大谱界用于实际 `productFreePart`。 |

解析替换证明仍需构造 `T12PhysicalInputs.assemble` 或 `T12ArchivePhysicalInputs.assemble`。两条入口都还需要对应的具体质量证书。上游对接清单基于锁定提交的源码签名。

## 分模块构建与公理审计

默认 `lake build` 成功，共 3692 个构建任务。本项目 109 个子模块和根入口均有 `.olean`。源码扫描未发现 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`。

构建日志中的 332 条 `#print axioms` 输出逐条核对。另从载入根入口后的 Lean 环境遍历了 2242 项项目声明，检查了传递公理依赖。

表中 `P` 表示 `propext`，`C` 表示 `Classical.choice`，`Q` 表示 `Quot.sound`，`∅` 表示无公理依赖。同一格中的声明共享该格所示输出。定理名省略共用的 `GoldbachT12.` 前缀。

| 模块 | 编译 | `#print axioms` |
| --- | --- | --- |
| `GoldbachT12` | 通过 | 根导入入口 |
| `Comparison.AdmissionColumns` | 通过 | `P` · `T12.t12LM3Columns_count`, `T12.t12LM3Columns_valid`<br>`P, Q` · `T12.t12LM3Column_valid`<br>`P, C, Q` · `T12.t12LM3Column_admits` |
| `Comparison.Admissions` | 通过 | `P, C, Q` · `T12.lm3Upper_sound`, `T12.lm3Check_sound`, `T12.lm3Side_sum`, `T12.lm3Check_sound_on_cells` |
| `Comparison.ArchiveInputs` | 通过 | `P, C, Q` · `T12.ArchiveIntervalInputs.initial_mean`, `T12.archiveKernel_nonprime_nonpos`, `T12.ArchiveIntervalInputs.terminal_bound`, `T12.ArchiveIntervalInputs.positive_mean` |
| `Comparison.ArchiveSummary` | 通过 | `P, C, Q` · `T12.archivedStageIntervals_outward`, `T12.le_roundedResidual`, `T12.archiveCharge_comonotone`, `T12.archiveChargeTotal_eq`, `T12.archivedRoundedCharge_eq`, `T12.archivedRoundedCharge_bound`, `T12.archivedRoundedNet_bound`<br>`P, Q` · `T12.archiveCharge_bounds` |
| `Comparison.ArchivedCubatureRules` | 通过 | `P, C, Q` · `T12.archivedGrundmannMoller_moments` |
| `Comparison.ArchivedDegreeTwoPartition` | 通过 | `P, C, Q` · `T12.degreeTwo_archive_rows`, `T12.degreeTwo_archive_replay`, `T12.degreeTwo_archive_mass`, `T12.degreeTwo_orderedTruncatedSlice_eq` |
| `Comparison.ArchivedDegreeTwoSlice` | 通过 | `P, C, Q` · `T12.degreeTwoSlice_archived_mass` |
| `Comparison.ArchivedPrice` | 通过 | `P, C, Q` · `T12.endpointExponent_degree`, `T12.archivedPrice_arithmetic`, `T12.comparisonKernel_positive_mean_of_archived_bounds` |
| `Comparison.ArchivedSimplexMass` | 通过 | `P, C, Q` · `T12.archiveSimplexBoundsAt_sound` |
| `Comparison.CellMassSum` | 通过 | `P, C, Q` · `T12.addHaar_linearLevelSet`, `T12.integral_cells`, `T12.cellPartition_ae_cover`, `T12.integral_cells_outward`, `T12.integral_cells_outward_of_volume` |
| `Comparison.CoupledPricing` | 通过 | `P, C, Q` · `T12.layerMass_mono_codes`, `T12.layerMass_le_of_fiberMass_le`, `T12.comonotone_layer_min`, `T12.terminalCharge_mean_le_coupling` |
| `Comparison.CubatureChecks.Dim1` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim1_order1`, `T12.checkGrundmannMoller_dim1_order2`, `T12.checkGrundmannMoller_dim1_order3`, `T12.checkGrundmannMoller_dim1_order4`, `T12.checkGrundmannMoller_dim1_order5` |
| `Comparison.CubatureChecks.Dim2` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim2_order1`, `T12.checkGrundmannMoller_dim2_order2`, `T12.checkGrundmannMoller_dim2_order3`, `T12.checkGrundmannMoller_dim2_order4`, `T12.checkGrundmannMoller_dim2_order5` |
| `Comparison.CubatureChecks.Dim3` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim3_order1`, `T12.checkGrundmannMoller_dim3_order2`, `T12.checkGrundmannMoller_dim3_order3`, `T12.checkGrundmannMoller_dim3_order4`, `T12.checkGrundmannMoller_dim3_order5` |
| `Comparison.CubatureChecks.Dim4` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim4_order1`, `T12.checkGrundmannMoller_dim4_order2`, `T12.checkGrundmannMoller_dim4_order3`, `T12.checkGrundmannMoller_dim4_order4`, `T12.checkGrundmannMoller_dim4_order5` |
| `Comparison.CubatureChecks.Dim5` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim5_order1`, `T12.checkGrundmannMoller_dim5_order2`, `T12.checkGrundmannMoller_dim5_order3`, `T12.checkGrundmannMoller_dim5_order4` |
| `Comparison.CubatureChecks.Dim5Order5` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim5_order5` |
| `Comparison.CubatureChecks.Dim6` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim6_order1`, `T12.checkGrundmannMoller_dim6_order2`, `T12.checkGrundmannMoller_dim6_order3`, `T12.checkGrundmannMoller_dim6_order4` |
| `Comparison.CubatureChecks.Dim6Order5` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim6_order5` |
| `Comparison.CubatureChecks.Dim7` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim7_order1`, `T12.checkGrundmannMoller_dim7_order2`, `T12.checkGrundmannMoller_dim7_order3`, `T12.checkGrundmannMoller_dim7_order4` |
| `Comparison.CubatureChecks.Dim7Order5` | 通过 | `P, C, Q` · `T12.checkGrundmannMoller_dim7_order5` |
| `Comparison.CubatureConvolution` | 通过 | `P, C, Q` · `T12.oddPowerCoefficients_eq` |
| `Comparison.CubatureError` | 通过 | `P, C, Q` · `T12.inverse_midpoint_geometric_error`, `T12.signed_cubature_error_ae`, `T12.signed_cubature_error`, `T12.floor_node_error`, `T12.cubature_outward_grid` |
| `Comparison.DegreeTwoCells` | 通过 | `P, C, Q` · `T12.degreeTwoInterval_integrable`, `T12.degreeTwoReplay_sound` |
| `Comparison.DegreeTwoPartition` | 通过 | `P, C, Q` · `T12.checkDegreeTwoRows_sound`, `T12.degreeTwoPartitionReplay_sound` |
| `Comparison.GrundmannMoller` | 通过 | `P, C, Q` · `T12.grundmannMoller_nodes_inside`, `T12.grundmannMoller_degree3_dim1` |
| `Comparison.GrundmannMollerSymmetry` | 通过 | `P, C, Q` · `T12.grundmannMoller_moment_perm`, `T12.rationalSimplexMoment_perm`, `T12.grundmannMollerMomentFast_eq`, `T12.checkGrundmannMollerSorted_sound` |
| `Comparison.HomogeneousRatio` | 通过 | `P, C, Q` · `T12.completeHomogeneous_ratio` |
| `Comparison.HomogeneousSeries` | 通过 | `P, C, Q` · `T12.hasSum_completeHomogeneous`, `T12.abs_completeHomogeneous_le` |
| `Comparison.HomogeneousTail` | 通过 | `P, C, Q` · `T12.completeHomogeneous_geometric_bound`, `T12.inverse_product_total_degree_error` |
| `Comparison.OrderedCellCertificate` | 通过 | `P, C, Q` · `T12.rationalSimplexRegion_volume_real`, `T12.rationalSimplexRegion_isCompact`, `T12.rationalSimplexRegion_subset_ordered`, `T12.orderedTruncatedSlice_density_integrable` |
| `Comparison.OrderedCompositions` | 通过 | `P, C, Q` · `T12.mem_orderedCompositions` |
| `Comparison.OrderedMassCertificate` | 通过 | `P, C, Q` · `T12.orderedTruncatedSlice_mass_of_rational_cells` |
| `Comparison.OrderedSimplexMap` | 通过 | `P, C, Q` · `T12.orderedGapMatrix_det`, `T12.orderedGapMap_apply`, `T12.orderedGapMap_volume` |
| `Comparison.OrderedSimplexVolume` | 通过 | `P, C, Q` · `T12.orderedTruncatedSlice_eq_image`, `T12.orderedTruncatedSlice_volume_real`, `T12.orderedTruncatedSlice_isCompact` |
| `Comparison.OutwardPricing` | 通过 | `P, C, Q` · `T12.pairMean_separable`, `T12.moment_mem_interval`, `T12.mul_le_productHi`, `T12.uncorrectedKernel_mean_factor`, `T12.uncorrectedKernel_mean_ge_outward` |
| `Comparison.PolynomialBeta` | 通过 | `P, C, Q` · `T12.integral_polynomialBeta` |
| `Comparison.ProjectedSimplex` | 通过 | `P, C, Q` · `T12.projectedSimplexMap_apply`, `T12.projectedSimplex_mass_eq`, `T12.projectedSimplex_isCompact`, `T12.projectedSimplex_volume_real`, `T12.projectedSimplex_mass_enclosure` |
| `Comparison.Quantiles` | 通过 | `P, C, Q` · `T12.integral_sameOrderQuantile_mul`, `T12.terminalCharge_mean_le_quantile` |
| `Comparison.RationalSimplexMass` | 通过 | `P, C, Q` · `T12.cast_simplexFloorEstimate`, `T12.cast_simplexErrorBudget`, `T12.cast_simplexEdgeDet`, `T12.rationalSimplexInterval_sound` |
| `Comparison.Residuals` | 通过 | `P, C, Q` · `T12.initial_bound`, `T12.uncorrectedKernel_le`, `T12.uncorrectedKernel_nonprime_le` |
| `Comparison.SimplexAffineVolume` | 通过 | `P, C, Q` · `T12.integral_simplexAffineImage`, `T12.simplexAffineImage_volume_real`, `T12.simplexAffineImage_volume_real_of_radius` |
| `Comparison.SimplexCubature` | 通过 | `P, C, Q` · `T12.integral_barycentric_powerMonomial`, `T12.checkSimplexNodes_sound`, `T12.checkSimplexMoments_sound`, `T12.integral_simplexPolynomial_eq_cubature` |
| `Comparison.SimplexDensity` | 通过 | `P, C, Q` · `T12.affineSimplexCoordinate_mem_Icc`, `T12.midpoint_relative_bound`, `T12.simplexReciprocalDensity_integrable`, `T12.densityTruncation_degree`, `T12.densityTruncation_error` |
| `Comparison.SimplexMassEnclosure` | 通过 | `P, C, Q` · `T12.simplexReciprocalMass_enclosure` |
| `Comparison.SimplexMoments` | 通过 | `P, C, Q` · `T12.integral_simplexMonomial`, `T12.coordinateSimplex_volume_real_of_radius`, `T12.coordinateSimplex_volume_real`, `T12.normalizedSimplexMeasure_isProbabilityMeasure`, `T12.integral_normalized_simplexMonomial` |
| `Comparison.SimplexSlices` | 通过 | `P, C, Q` · `T12.coordinateSimplex_isCompact`, `T12.integral_simplexMonomial_slice` |
| `Comparison.TerminalCharge` | 通过 | `P, C, Q` · `T12.layer_sum`, `T12.product_le_terminalCharge`, `T12.chargeLayer_mean_le`, `T12.terminalCharge_mean_le` |
| `Core` | 通过 | `P, C, Q` · `norm_phase`, `phase_add`, `ProbabilityWeight`, `WideFareyChart`, `NarrowFareyChart`, `S`, `S'`, `additiveEnergy` |
| `Endpoint.BranchClosure` | 通过 | `P, C, Q` · `_private.GoldbachT12.Endpoint.BranchClosure.0.GoldbachT12.Endpoint.rectangleCount_scaled`, `Endpoint.CenteredSlot.toSchurCore`, `Endpoint.l17_slotDecomposition`, `Endpoint.l23_slotDecomposition`, `Endpoint.l17_l23_mixed_of_freeSpectrum` |
| `Endpoint.Covering` | 通过 | `P, C, Q` · `Endpoint.retain_quarter`, `Endpoint.sum_energy_extend`, `Endpoint.local_count_of_energy`, `Endpoint.classicalExceptions_dyadic` |
| `Endpoint.EnergyClosure` | 通过 | `P, C, Q` · `Endpoint.gap_sum_eq_integral`, `Endpoint.discrepancy_forces_spectral_mass`, `Endpoint.energy_of_comparison` |
| `Endpoint.FareyTransfer` | 通过 | `P, C, Q` · `Endpoint.reduced_farey_eq_of_close`, `Endpoint.farey_low_height_eq`, `Endpoint.farey_lowWide_height_eq`, `Endpoint.upperSpectrum_narrow_subset_wide`, `Endpoint.l20_wideSet_to_narrowProbability` |
| `Endpoint.GrowthParameters` | 通过 | `P, C, Q` · `Endpoint.growth_parameters`, `Endpoint.fixed_growthWindow` |
| `Endpoint.LocalEndpoint` | 通过 | `P, C, Q` · `Endpoint.l23_localEnergy` |
| `Endpoint.PhysicalComparison` | 通过 | `P, C, Q` · `Endpoint.fourierSum_product_coefficient`, `Endpoint.physical_gap_of_comparison` |
| `Endpoint.PrefixPullback` | 通过 | `P, C, Q` · `Endpoint.quotient_height_pullback`, `Endpoint.quotient_upperHeight`, `Endpoint.measurePreserving_prefix`, `Endpoint.squareIntegral_prefix_preimage`, `Endpoint.prefixProbability_squareMass`, `Endpoint.prefixProbability_span`, `Endpoint.quotientSpectrum_integral_le`, `Endpoint.l11_l20_prefixSet_to_narrowProbability` |
| `Endpoint.PrefixTransfer` | 通过 | `P, C, Q` · `Endpoint.l11_residue_spectrum`, `Endpoint.residueProbability`, `Endpoint.residueProbability_squareMass`, `Endpoint.residueProbability_fourier`, `Endpoint.residueProbability_span`, `Endpoint.l11_quotient_spectrum` |
| `Endpoint.ScaledHighRows` | 通过 | `P, C, Q` · `L15.highRows_scaled_budget` |
| `Endpoint.SpectrumTransfer` | 通过 | `P, C, Q` · `Endpoint.l20_squareIntegralTransfer` |
| `Endpoint.Targets` | 通过 | `P, C, Q` · `Endpoint.sumQuarters_cover`, `Endpoint.additiveEnergy_mono`, `Endpoint.additiveEnergy_one`, `Endpoint.energy_count_bound` |
| `Endpoint.TupleSpectrum` | 通过 | `P, C, Q` · `Endpoint.additiveEnergy_fiber_sq`, `Endpoint.tupleProbability_squareMass`, `Endpoint.tupleProbability_fourier`, `Endpoint.tupleProbability_spectrum`, `Endpoint.tupleProbability_span` |
| `Endpoint.TypeIClosure` | 通过 | `P, C, Q` · `Endpoint.probabilitySpectrum_measureReal_le`, `Endpoint.typeI_squareIntegral_of_envelope` |
| `Interfaces` | 通过 | `P, C, Q` · `DirichletGRHInput`, `SpectralInputs`, `DrollModelInputs` |
| `L15.FareyArcs` | 通过 | `P, C, Q` · `L15.integral_centeredArc_le`, `L15.chart_arc_mem` |
| `L15.FareyEnvelope` | 通过 | `P, C, Q` · `L15.integral_farey_envelope` |
| `L15.FejerKernel` | 通过 | `P, C, Q` · `L15.fejer_expansion`, `L15.fejerCoeff_half`, `L15.correlation_zero`, `L15.integral_probability_character` |
| `L15.Fourier` | 通过 | `P, C, Q` · `L15.integral_phase`, `L15.integral_sq_fourier`, `L15.norm_dirichletBlock_mul_norm_le`, `L15.norm_dirichletBlock_neg` |
| `L15.HighRows` | 通过 | `P, C, Q` · `L15.integrate_highRows` |
| `L15.L2` | 通过 | `P, C, Q` · `L15.mixed_cauchy_le` |
| `L15.LowRows` | 通过 | `P, C, Q` · `L15.restricted_row_le`, `L15.integrate_lowRows_mode` |
| `L15.Mixture` | 通过 | `P, C, Q` · `L15.integrate_rectangle_mixture` |
| `L15.OuterArcs` | 通过 | `P, C, Q` · `L15.usefulSpectrum_dominates`, `L15.envelope_piece_square_le`, `L15.envelope_piece_square_le_scaled` |
| `L15.PrimeCharge` | 通过 | `P, C, Q` · `L15.support_difference_bound`, `L15.prime_divisors_of_difference`, `L15.correlation_prime_charge` |
| `L15.PrimeDivisors` | 通过 | `P, C, Q` · `L15.prime_divisor_count`, `L15.divisor_count_subpower` |
| `L15.PrimeRows` | 通过 | `P, C, Q` · `L15.probabilityFejer_expansion`, `L15.primeRow_expansion`, `L15.primeRow_upper` |
| `L15.RationalSamples` | 通过 | `P, C, Q` · `L15.complete_rational_character`, `L15.rational_samples_square_le` |
| `L15.ScaleBudgets` | 通过 | `P, C, Q` · `L15.clog_le_logScale`, `L15.highRows_log_budget` |
| `L15.Schur` | 通过 | `P, C, Q` · `L15.symmetric_schur`, `L15.pairing_square_integral`, `L15.norm_short_gram_le` |
| `L15.StepWindows` | 通过 | `P, C, Q` · `L15.integrate_dirichlet_step` |
| `L15_PrimeSchurClosure` | 通过 | `P, C, Q` · `L15.l15_scaledPrimeSchurClosure`, `L15.l15_primeSchurClosure` |
| `L16.AffineIntervals` | 通过 | `P, C, Q` · `L16.affine_log_integer_interval` |
| `L16.Branch` | 通过 | `P, C, Q` · `L16.BranchLogForm.restore_value`, `L16.RoughPrimeBranch.stopped_integrand`, `L16.RoughPrimeBranch.roughPart_support` |
| `L16.BranchErrors` | 通过 | `P, C, Q` · `L16.RoughPrimeBranch.original_fourier_mass`, `L16.RoughPrimeBranch.truncation_fourier_moment`, `L16.RoughPrimeBranch.squarefree_fourier_moment`, `L16.RoughPrimeBranch.integral_sq_finiteTransform_add_le` |
| `L16.BranchRectangles` | 通过 | `P, C, Q` · `L16.RoughPrimeBranch.exists_stop_interval`, `L16.RoughPrimeBranch.stoppedSlot_rectangles` |
| `L16.Decomposition` | 通过 | `P, C, Q` · `L16.roughPart_stopping_decomposition`, `L16.original_weight_decomposition` |
| `L16.DivisorMoments` | 通过 | `P, C, Q` · `L16.divisorPower_le_convolution`, `L16.divisor_moment` |
| `L16.DyadicDecomposition` | 通过 | `P, C, Q` · `L16.dyadicWindows_card_le`, `L16.dyadicWindows_scales`, `L16.sum_dyadic_windows` |
| `L16.IntervalFourier` | 通过 | `P, C, Q` · `L16.interval_fourier`, `L16.interval_coefficient_le`, `L16.sum_modeWeight_le` |
| `L16.L2Error` | 通过 | `P, C, Q` · `L16.integral_sq_finite_fourier`, `L16.sieve_product_error`, `L16.sieve_fourier_L2_error_of_bound`, `L16.sieve_fourier_L2_error` |
| `L16.LabelledStopping` | 通过 | `P, C, Q` · `L16.factorLabels_card_le`, `L16.reindex_labelled_stop`, `L16.reindex_stopped_sum` |
| `L16.LogError` | 通过 | `P, C, Q` · `L16.RoughPrimeBranch.truncation_log_bound`, `L16.RoughPrimeBranch.squarefree_log_bound` |
| `L16.PrimeMoments` | 通过 | `P, C, Q` · `L16.primeProduct_dvd_iff`, `L16.smallPrime_productMoment`, `L16.smallPrime_exponentialMoment`, `L16.smallPrime_exponentialMoment_le` |
| `L16.PrimeRectangle` | 通过 | `P, C, Q` · `L16.StoppingBlock.shortWeight_norm`, `L16.StoppingBlock.total_modeWeight`, `L16.StoppingBlock.longWeight_norm_le`, `L16.StoppingBlock.value_eq_rectangle` |
| `L16.SquarefreeError` | 通过 | `P, C, Q` · `L16.squareMultiples_card_le`, `L16.dropping_squarefree_fourier_error` |
| `L16.Stopping` | 通过 | `P, C, Q` · `L16.rough_stopping_identity`, `L16.rough_product_stopping` |
| `L16.StoppingBudgets` | 通过 | `P, C, Q` · `L16.dyadic_rectangle_bounds`, `L16.dyadic_rectangle_count`, `L16.StoppingBlock.longWeight_sq_le`, `L16.rough_squarefree_divisor_bound` |
| `L16.TruncatedSieve` | 通过 | `P, C, Q` · `L16.truncatedSieve_eq_binomial`, `L16.truncated_sieve_error`, `L16.truncated_prefix_length` |
| `L16.TruncationMoment` | 通过 | `P, C, Q` · `L16.sieveErrorMajorant_mono`, `L16.sieveError_scaled_moment`, `L16.sieveError_log_moment`, `L16.sieveError_log_cutoff` |
| `L16_PrimeStopping` | 通过 | `P, C, Q` · `L16.l16_stopping_decomposition`, `L16.l16_rectangle_count`, `L16.l16_prefix_bound`, `L16.l16_rectangle_budgets`, `L16.l16_thin_error`, `L16.l16_primeStopping` |
| `L17_L23_EndpointMain` | 通过 | `P, C, Q` · `Endpoint.l23_energy`, `Endpoint.l17_fixedEnergy`, `Endpoint.endpoint_counts`, `Endpoint.t12_endpoint`, `Endpoint.t12_endpoint_of_archive_intervals` |
| `L20_ProbSpectrumCover` | 通过 | `P, C, Q` · `l20_probSpectrumCover`, `l20_scaledSpectrumCover`, `l20_integralTransfer`, `l20_scaledIntegralTransfer` |
| `L22.PrimeSums` | 通过 | `P, C, Q` · `L22.prime_log_reciprocal_le`, `L22.prime_reciprocal_le` |
| `L22.ProductSieve` | 通过 | `P, C, Q` · `L22.productSieve_prefix`, `L22.smoothDivisors_sum`, `L22.productSieve_error_of_dvd` |
| `L22.RankinMoment` | 通过 | `P, C, Q` · `L22.longDivisorCount_le`, `L22.rankin_longDivisorMoment` |
| `L22.UniformMoment` | 通过 | `P, C, Q` · `L22.tilted_prime_sum_le`, `L22.tilted_prime_sum_uniform`, `L22.uniform_longDivisorMoment` |
| `L22_ProductTruncation` | 通过 | `P, C, Q` · `L22.product_decomposition`, `L22.productTail_fourier_moment`, `L22.l22_productTruncation` |
| `LogScale` | 通过 | `P, C, Q` · `logScale_power_bound` |
| `T12_ComparisonKernel` | 通过 | `P, C, Q` · `T12.residualCode_eq`, `T12.comparisonKernel_nonprime_nonpos`, `T12.comparisonKernel_mean_lower` |
