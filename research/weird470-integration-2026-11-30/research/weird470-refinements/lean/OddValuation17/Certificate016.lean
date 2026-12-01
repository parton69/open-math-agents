import OddValuation17.Certificate015

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk128 : Certificate := (E (J 23 (P (P (P (P (P (P (S (State.search 41503 53200 37 3) chunk127) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 483 D) D)) D) D) (E (J 533 D) D)) D) D) (E (J 599 D) D)) D) (E (J 655 D) D)) D) D) (E (J 773 D) D)) D) D) (E (J 961 D) D)) (E (J 1051 D) D)) D) D) D) D) (E (J 2117 D) D)) (E (J 2717 D) D)) D) D) (E (J 27701 D) D))) (E (J 149 D) D))) (E (J 181 (P D D)) (E (J 229 D) D))) D) D)) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 191 D) D)) D) D) (E (J 265 D) D)) (E (J 311 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P D D) (E (J 351 D) D)) D) D) (E (J 717 D) D)) (E (J 1183 D) D)) D)) D)) D) (E (J 63 (P (P (P (P D (E (J 577 D) D)) D) (E (J 1109 D) D)) D)) D)) (E (J 67 (P (P (P D (E (J 997 D) D)) (E (J 1607 D) D)) D)) D)) D) (E (J 81 D) D)) D) D) (E (J 143 D) D)) (E (J 207 D) D)) D)) (E (J 25 (P (P (P D (E (J 143 D) D)) (E (J 209 D) D)) D)) (E (J 25 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk128 : (State.power 343 400 11 2 3).Closed :=
  checkCertificate_sound cert_chunk128 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk129 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 59 D) (E (J 63 D) D))) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 65 D) D))) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (J 125 D) (E (J 143 D) D))) (E (J 171 D) (E (J 213 D) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 71 D) D)) D) (E (J 89 D) D)) D) D) (E (J 161 D) D)) (E (J 247 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk129 : (State.search 45619 56020 23 3).Closed :=
  checkCertificate_sound cert_chunk129 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk130 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 39 D) (E (J 41 D) D))) (E (P (P (P D D) D) (E (J 41 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) D))) D) (E (P (S (State.search 45619 56020 23 3) chunk129) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 95 D) D)) D) D) (E (J 187 D) D)) (E (J 311 D) D)) D)) D)) D) (E (P (P D (E (J 25 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk130 : (State.search 2401 2801 19 4).Closed :=
  checkCertificate_sound cert_chunk130 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk131 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 49 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 93 D) (E (J 101 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) (E (J 81 D) D))) D) (E (J 91 D) (E (J 97 D) D))) (E (J 101 D) (E (J 109 D) D))) D) (E (J 139 D) (E (J 153 D) D))) D) D) (E (J 471 D) (E (J 895 D) D)))) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3181 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk131 : (State.search 40817 50418 23 3).Closed :=
  checkCertificate_sound cert_chunk131 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk132 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) (E (J 133 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) (E (J 131 D) D)) (E (J 153 D) D)) D) (E (J 253 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) (E (J 197 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 1215 D) D))) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk132 : (State.search 693889 859907 19 3).Closed :=
  checkCertificate_sound cert_chunk132 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk133 : Certificate := (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) (E (J 67 D) D))) D) (E (P (P (P D D) (E (J 67 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 81 D) (E (J 83 D) D))) (E (P (P (P (P (P D D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) (E (J 87 D) D))) D) (E (J 101 D) (E (J 107 D) D))) (E (J 115 D) (E (J 123 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk133 : (State.search 31213 39214 37 3).Closed :=
  checkCertificate_sound cert_chunk133 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk134 : Certificate := (P (P (P (P (S (State.search 31213 39214 37 3) chunk133) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 149 D) (E (J 159 D) D))) D) (E (J 211 D) (E (J 237 D) D))) (E (J 275 D) (E (J 327 D) D))) D) (E (J 937 D) (E (J 2817 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 379 D) D)) D) (E (J 17115 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) (E (J 153 D) D))) D) D) (E (J 221 D) (E (J 245 D) D))) D) (E (J 385 D) (E (J 485 D) D))) (E (J 673 D) (E (J 1107 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) (E (J 131 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 295 D) D)) D) (E (J 693 D) D)) (E (J 2985 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk134 : (State.search 31213 39214 29 3).Closed :=
  checkCertificate_sound cert_chunk134 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk135 : Certificate := (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 255 D) D)) D) (E (J 261 D) D)) (E (J 263 D) D)) D) (E (J 269 D) D)) D) D) D) D) D) (E (J 289 D) D)) D) D) D) D) D) (E (J 315 D) D)) (E (J 319 D) D)) D) (E (J 331 D) D)) (E (J 337 D) D)) D) D) D) D) (E (J 373 D) D)) (E (J 381 D) D)) D) D) (E (J 411 D) D)) D) D) (E (J 451 D) D)) D) (E (J 481 D) D)) D) D) (E (J 543 D) D)) D) D) (E (J 629 D) D)) (E (J 665 D) D)) D) D) D) D) (E (J 979 D) D)) (E (J 1091 D) D)) D) D) (E (J 1709 D) D)) D) (E (J 2885 D) D)) D) D)) (E (J 179 D) (E (J 183 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk135 : (State.power 31213 39214 19 1 2).Closed :=
  checkCertificate_sound cert_chunk135 _ (by decide +kernel)

end OddValuation17
