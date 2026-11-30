import OddHighExponent.Certificate029

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk240 : Certificate := (E (J 21 (P (P (P (S (State.search 2261 2880 29 3) chunk238) D) D) (E (J 317 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 2795 D) D)) D) D) (E (J 3221 D) D)) D) (E (J 3595 D) D)) (E (J 3821 D) D)) D) D) D) D) (E (J 5669 D) D)) D) D) (E (J 8145 D) D)) D) D) D) D) D) D)) (E (J 751 D) (E (J 797 D) D))))) (E (J 21 (P (P (P (P (P (P (P (P (P (S (State.search 42959 54864 41 3) chunk239) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) (E (J 413 D) D)) D) (E (J 629 D) D)) D) D) (E (J 7037 D) D))) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 397 D) D)) D) (E (J 457 D) D)) (E (J 495 D) D)) D) (E (J 601 D) D)) (E (J 679 D) D)) D) (E (J 937 D) D)) D) D) D) (E (J 6717 D) D))) (E (J 95 D) D))) (E (J 107 (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 2787 D) D)) D) (E (J 27161 D) D))) (E (J 123 D) D))) D) D) (E (J 1955 D) D))) (E (J 21 (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 87 D) D)) (E (J 109 D) D)) D) D) (E (J 2679 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk240 : (State.power 119 144 19 1 3).Closed :=
  checkCertificate_sound cert_chunk240 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk241 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 245 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 661 D) D)) (E (J 2473 D) D))) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 (P D D)) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 383 D) D)) D) D) (E (J 1371 D) D)) D)) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk241 : (State.search 46529 58944 31 3).Closed :=
  checkCertificate_sound cert_chunk241 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk242 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 251 D) D)) D) (E (J 709 D) D))) (E (J 35 D) D))) (E (P D (E (J 35 D) D)) D))) D) D) (E (P (P (P (S (State.search 46529 58944 31 3) chunk241) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) D)) (E (J 305 D) D)) D) (E (J 407 D) D)) D) D) (E (J 991 D) D)) (E (J 2167 D) D))) (E (J 61 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 55 D) D)) (E (J 63 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk242 : (State.search 2023 2456 23 4).Closed :=
  checkCertificate_sound cert_chunk242 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk243 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 73 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 107 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 195 D) D)) (E (J 219 D) D)) D) D) (E (J 371 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 215 D) D)) D) D) (E (J 313 D) D)) (E (J 379 D) D)) D) D) (E (J 1325 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk243 : (State.search 38437 49120 43 3).Closed :=
  checkCertificate_sound cert_chunk243 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk244 : Certificate := (E (J 23 (P (P (P (P (P (P (P (P (P (S (State.search 38437 49120 43 3) chunk243) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 481 D) D)) (E (J 653 D) D)) D) D)) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 313 D) D)) D) D) (E (J 461 D) D)) (E (J 561 D) D)) D) (E (J 1049 D) D)) D) D)) D)) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 351 D) D)) D) D) D) D) D) D) (E (J 533 D) D)) D) (E (J 643 D) D)) (E (J 721 D) D)) D) (E (J 975 D) D)) (E (J 1197 D) D)) D) (E (J 2319 D) D)) D)) (E (J 101 D) D))) (E (J 115 (P (P (P (P (P (P (P D D) (E (J 1445 D) D)) D) D) D) D) D)) (E (J 133 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 167 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk244 : (State.power 2023 2456 19 1 3).Closed :=
  checkCertificate_sound cert_chunk244 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk245 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E (P D (E D D)) D)) D) D))) D) D) (E (P (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) (E (P (P (P D (E (J 49 D) (E (J 51 D) D))) D) (E (J 55 D) (E (J 57 D) D))) (E (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 69 D) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) (E (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D)) D) D) D))) (S (State.power 119 144 29 1 3) chunk232)) D) D) (E (P (P (S (State.search 2737 3456 29 3) chunk234) D) D) (E (P (P (S (State.search 62951 79632 29 3) chunk235) D) D) (E (P (P (P (P (P D D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) D)))) D) (S (State.power 119 144 19 1 3) chunk240)) (E (P (P (S (State.search 2023 2456 23 4) chunk242) D) (S (State.power 2023 2456 19 1 3) chunk244)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P (P D (E (J 263 D) D)) D) (E (J 819 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 39 (P (P D (E (J 757 D) D)) (E (J 4703 D) D))) D)) D) D) (E (J 51 D) D)) (E (J 57 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) (E (J 119 D) D)) D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk245 : (State.power 7 8 17 1 4).Closed :=
  checkCertificate_sound cert_chunk245 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk246 : Certificate := (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 63 D) D))) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) (E (J 71 D) D))) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 113 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 121 D) (E (J 129 D) D))) D) (E (J 159 D) (E (J 173 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 99 D) D)) D) D) (E (J 131 D) D)) D) (E (J 175 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 179 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk246 : (State.power 91 112 37 1 3).Closed :=
  checkCertificate_sound cert_chunk246 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk247 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (P D (E (J 67 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) (E (J 75 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 121 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) (E (J 113 D) D))) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 151 D) (E (J 159 D) D))) D) D) (E (J 235 D) (E (J 263 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 269 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk247 : (State.search 2821 3584 43 3).Closed :=
  checkCertificate_sound cert_chunk247 _ (by decide +kernel)

end OddHighExponent
