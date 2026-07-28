fs = import('fs')

opt_default = [
    '--mmu-index-function=tb_mmu_index',
    '--tcg-global-mappings=mappings',
    '--translate-all-helpers'
]

sources = [
    'scalar.c',
    'ldst.c',
    'cpustate.c',
    'vector.c',
]

sources_vector_layout = [
    'vector-constant-b64low.c'
]

diff = find_program('diff')

foreach s : sources
    name = s.split('.')[0]
    name_ll = name + '.ll'

    ll = custom_target(name_ll,
        input: s,
        output: name_ll,
        command: [clang, '-O0', '-Xclang', '-disable-O0-optnone',
                  '-g', '-S', '-emit-llvm', '-I', join_paths(meson.source_root(), 'include'), '-o', '@OUTPUT@', '@INPUT@']
    )

    output_prefix = join_paths(meson.current_build_dir(), name + '-' + version_major.to_string())
    test(name + '-run-' + version_major.to_string(),
        pipeline,
        args: [ll,
               '--output-enabled=' + output_prefix + '-enabled',
               '--output-log=' + output_prefix + '-log',
               '--output-source=' + output_prefix + '.c',
               '--output-header=' + output_prefix + '.h',
               '--mmu-index-function=tb_mmu_index',
               '--tcg-global-mappings=mappings',
               '--translate-all-helpers'],
        suite: 'end-to-end')

    ref = join_paths(meson.current_source_dir(), 'ref', name + '-' + version_major.to_string() + '.c')
    if fs.exists(ref)
        test(name + '-diff-' + version_major.to_string(),
            diff,
            args: ['-u', output_prefix + '.c', ref ], suite: 'end-to-end')
    endif
endforeach


foreach s : sources_vector_layout
    name = s.split('.')[0]
    name_ll = name + '.ll'

    ll = custom_target(name_ll,
        input: s,
        output: name_ll,
        command: [clang, '-O0', '-Xclang', '-disable-O0-optnone',
                  '-g', '-S', '-emit-llvm', '-I', join_paths(meson.source_root(), 'include'), '-o', '@OUTPUT@', '@INPUT@']
    )

    foreach size : [8,16,32,64]
        foreach lane0 : ['LeastSignificant', 'MostSignificant']
            foreach big_endian: ['true', 'false']
                test_str = big_endian[0] + size.to_string() + lane0[0] + '-' + version_major.to_string()
                output_prefix = join_paths(meson.current_build_dir(), name + '-' + test_str)
                test(name + '-run-' + test_str,
                    pipeline,
                    args: [ll,
                           '--output-enabled=' + output_prefix + '-enabled',
                           '--output-log=' + output_prefix + '-log',
                           '--output-source=' + output_prefix + '.c',
                           '--output-header=' + output_prefix + '.h',
                           '--mmu-index-function=tb_mmu_index',
                           '--tcg-global-mappings=mappings',
                           '--translate-all-helpers',
                           '--vec-force-big-endian=' + big_endian,
                           '--vec-block-bytes=' + size.to_string(),
                           '--vec-lane-0=' + lane0,
                    ],
                    suite: 'end-to-end')
                ref = join_paths(meson.current_source_dir(), 'ref', name + '-' + test_str)
                if fs.exists(ref)
                    test(name + '-diff-' + test_str,
                        diff,
                        args: ['-u', output_prefix + '.c', ref ], suite: 'end-to-end')
                endif
            endforeach
        endforeach
    endforeach
endforeach
