import OddValuation17.Certificate021

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk176 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) (E (J 119 D) D))) (E (J 121 D) (E (J 123 D) D))) D) (E (J 127 D) (E (J 127 D) D))) (E (J 129 D) (E (J 131 D) D))) D) (E (J 137 D) (E (J 139 D) D))) D) D) D) (E (J 157 D) (E (J 159 D) D))) D) D) (E (J 179 D) (E (J 185 D) D))) D) (E (J 201 D) (E (J 207 D) D))) D) D) (E (J 253 D) (E (J 267 D) D))) (E (J 281 D) (E (J 297 D) D))) D) (E (J 367 D) (E (J 399 D) D))) D) D) (E (J 783 D) (E (J 987 D) D))) (E (J 1369 D) (E (J 2231 D) D))) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 261 D) D)) D) D) (E (J 359 D) D)) (E (J 415 D) D)) D) (E (J 635 D) D)) D) D) (E (J 7795 D) D))) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk176 : (State.power 1805 2286 29 1 2).Closed :=
  checkCertificate_sound cert_chunk176 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk177 : Certificate := (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 227 D) D)) D) D) D) D) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) (E (J 361 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 439 D) D)) (E (J 457 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 783 D) D)) D) (E (J 965 D) D)) D) D) D) D) D) D) (E (J 14521 D) D))) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 485 D) D)) (E (J 497 D) D)) D) (E (J 525 D) D)) (E (J 541 D) D)) D) D) D) D) (E (J 641 D) D)) (E (J 667 D) D)) D) D) (E (J 765 D) D)) D) D) (E (J 909 D) D)) D) (E (J 1049 D) D)) D) D) (E (J 1387 D) D)) D) D) (E (J 2133 D) D)) (E (J 2627 D) D)) D) D) D) D)) (E (J 141 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk177 : (State.power 1805 2286 23 1 2).Closed :=
  checkCertificate_sound cert_chunk177 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk178 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) (E (P (P D (E (J 149 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) (E (J 175 D) D))) D) (E (J 237 D) (E (J 271 D) D))) (E (P (P (P (P D D) (E (J 179 D) D)) D) (E (J 275 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk178 : (State.search 34295 43440 41 3).Closed :=
  checkCertificate_sound cert_chunk178 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk179 : Certificate := (P (P (P (P (P (S (State.search 34295 43440 41 3) chunk178) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 279 D) (E (J 319 D) D))) D) (E (J 609 D) (E (J 897 D) D))) (E (J 1869 D) D))) (E (J 41 (P (P (P (P (P (P D (E (J 191 D) D)) D) D) (E (J 349 D) D)) D) (E (J 1073 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1163 D) D)) D)) (E (J 53 (P (P (P D (E (J 575 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk179 : (State.search 34295 43440 31 3).Closed :=
  checkCertificate_sound cert_chunk179 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk180 : Certificate := (P (P (P (P (S (State.search 34295 43440 31 3) chunk179) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 (P D D)) D)) D) (E (J 139 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) (E (J 293 D) D)) D) (E (J 387 D) D)) D) D) (E (J 877 D) D)) (E (J 1687 D) D)) D)) (E (J 61 (P D D)) D))) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 249 D) D)) D) D) D) D) D) (E (J 267 D) D)) (E (J 271 D) D)) D) (E (J 279 D) D)) (E (J 283 D) D)) D) D) D) D) (E (J 309 D) D)) (E (J 315 D) D)) D) D) (E (J 335 D) D)) D) D) (E (J 361 D) D)) D) (E (J 381 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 467 D) D)) (E (J 487 D) D)) D) D) D) D) (E (J 635 D) D)) (E (J 681 D) D)) D) D) (E (J 879 D) D)) D) (E (J 1113 D) D)) D) D) D) D) D) D)) (E (J 143 D) (E (J 145 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk180 : (State.search 34295 43440 23 3).Closed :=
  checkCertificate_sound cert_chunk180 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk181 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 237 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 279 D) D)) D) (E (J 611 D) D)) (E (J 1893 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk181 : (State.search 651605 825366 37 3).Closed :=
  checkCertificate_sound cert_chunk181 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk182 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) (E (J 77 D) D)))) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 91 D) (E (J 93 D) (E (J 93 D) D)))) (E (J 97 D) (E (J 99 D) (E (J 99 D) D)))) D) D) (E (J 117 D) (E (J 123 D) (E (J 123 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 79 D) D))) D) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk182 : (State.power 85 108 47 1 2).Closed :=
  checkCertificate_sound cert_chunk182 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk183 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) (E (J 91 D) D)))) D) (E (J 95 D) (E (J 97 D) (E (J 97 D) D)))) D) D) (E (J 111 D) (E (J 115 D) (E (J 115 D) D)))) (E (J 119 D) (E (J 123 D) (E (J 123 D) D)))) D) D) (E (J 153 D) (E (J 161 D) (E (J 161 D) D)))) D) D) (E (J 239 D) (E (J 269 D) (E (J 269 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 127 D) (E (J 131 D) D))) D) D) (E (J 167 D) (E (J 177 D) D))) D) D) (E (J 275 D) (E (J 313 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk183 : (State.power 85 108 43 1 2).Closed :=
  checkCertificate_sound cert_chunk183 _ (by decide +kernel)

end OddValuation17
