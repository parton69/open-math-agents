import OddValuation17.Certificate070

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk568 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 51 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 65 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 147 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) (E (J 211 D) D)) D) (E (J 357 D) D)) (E (J 593 D) D)) D)) D)) (E (J 41 (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 387 D) D)) D) (E (J 1561 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk568 : (State.search 48013 57920 23 4).Closed :=
  checkCertificate_sound cert_chunk568 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk569 : Certificate := (E (P (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) (E (P (P (P D (E (J 49 D) (E (J 51 D) D))) D) (E (J 55 D) (E (J 57 D) D))) (E (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (J 69 D) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) (E (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D)) D) D) (E (P (P D D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk569 : (State.power 119 144 31 1 3).Closed :=
  checkCertificate_sound cert_chunk569 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk570 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 51 (P D (E D D))) (E (J 53 D) D))) D) (E (P (P (P D D) (E (J 53 D) D)) D) D))) (E (P (P (P (P D D) (E (J 55 D) (E (J 57 D) D))) D) (E (J 61 D) (E (J 65 D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 65 D) (E (J 67 D) D))) D) (E (J 73 D) (E (J 77 D) D))) (E (J 81 D) (E (J 85 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 79 D) D)) (E (J 85 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 97 D) (E (J 101 D) D))) D) (E (J 119 D) (E (J 127 D) D))) (E (J 137 D) (E (J 149 D) D))) D) (E (J 213 D) (E (J 251 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 135 D) D)) (E (J 159 D) D)) D) (E (J 273 D) (E (J 337 D) D))) D) D) (E (P (P (P (P D D) (E (J 275 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk570 : (State.search 3451 4320 31 3).Closed :=
  checkCertificate_sound cert_chunk570 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk571 : Certificate := (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 163 D) D)) D) (E (J 283 D) (E (J 355 D) D))) D) D) (E (J 33 (P (P (P (P D (E (J 197 D) D)) D) (E (J 397 D) D)) D)) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 165 D) D)) D) (E (J 287 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk571 : (State.power 119 144 29 2 3).Closed :=
  checkCertificate_sound cert_chunk571 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk572 : Certificate := (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E D (E (J 61 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (J 67 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (J 95 D) (E (J 101 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) (E (J 71 D) D))) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 85 D) (E (J 89 D) D))) D) D) (E (J 107 D) (E (J 113 D) D))) D) (E (J 135 D) (E (J 147 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 115 D) D)) D) (E (J 147 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk572 : (State.search 2737 3456 41 3).Closed :=
  checkCertificate_sound cert_chunk572 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk573 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 95 D) D))) D) (E (J 99 D) (E (J 101 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 115 D) (E (J 117 D) D))) D) (E (J 127 D) (E (J 131 D) D))) D) D) (E (J 155 D) (E (J 161 D) D))) (E (J 169 D) (E (J 179 D) D))) D) D) (E (J 251 D) (E (J 275 D) D))) D) D) (E (J 613 D) (E (J 841 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 205 D) D)) D) D) (E (J 335 D) D)) D) D) (E (J 1605 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk573 : (State.power 2737 3456 31 1 2).Closed :=
  checkCertificate_sound cert_chunk573 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk574 : Certificate := (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) (E (J 107 D) D))) D) D) (E (J 117 D) (E (J 119 D) D))) D) (E (J 125 D) (E (J 127 D) D))) D) D) (E (J 143 D) (E (J 147 D) D))) (E (J 153 D) (E (J 157 D) D))) D) (E (J 175 D) (E (J 181 D) D))) D) D) (E (J 233 D) (E (J 249 D) D))) (E (J 269 D) (E (J 291 D) D))) D) D) (E (J 543 D) (E (J 671 D) D))) D) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) (E (J 185 D) D)) D) (E (J 219 D) D)) D) D) (E (J 319 D) D)) (E (J 387 D) D)) D) D) (E (J 1449 D) D))) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk574 : (State.power 2737 3456 29 1 2).Closed :=
  checkCertificate_sound cert_chunk574 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk575 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 181 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 337 D) D)) (E (J 539 D) (E (J 783 D) D))) D) (E (J 39 (P (P D (E (J 443 D) D)) (E (J 873 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk575 : (State.search 62951 79632 37 3).Closed :=
  checkCertificate_sound cert_chunk575 _ (by decide +kernel)

end OddValuation17
