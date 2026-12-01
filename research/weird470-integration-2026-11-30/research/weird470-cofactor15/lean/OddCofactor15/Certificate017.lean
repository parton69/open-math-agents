import OddCofactor15.Certificate016
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk136 : Certificate := (E (P (P (P (P (P D D) (E (P (P D (E (P D D) (E (P (P D D) D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D))) (E (S (State.search 187 216 19 4) chunk126) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 43 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 67 D) D)) (E (J 79 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (S (State.search 143 168 19 4) chunk128) (S (State.power 143 168 17 1 3) chunk130)) D) (E (P (P (S (State.search 1859 2196 19 4) chunk131) (E (S (State.search 31603 39528 19 3) chunk132) (E (P (P D D) (E (J 105 D) D)) D))) D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) D)))) (E (S (State.search 121 133 13 5) chunk135) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (J 39 D) D)) D) D)) (E (P (P (P D (E (J 53 D) D)) D) (E (J 99 D) D)) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk136 : (State.power 1 1 11 1 5).Closed :=
  checkCertificate_sound cert_chunk136 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk137 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 179 D) D)) (E (J 225 D) D)) D) (E (J 531 D) D)) D)) (E (J 35 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 187 D) D)) D) (E (J 293 D) D)) (E (J 435 D) D)) D)) (E (J 39 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk137 : (State.search 3059 3840 29 3).Closed :=
  checkCertificate_sound cert_chunk137 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk138 : Certificate := (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 95 D) D)) D) D) (E (P D D) D))) (E (P D (E (P D D) D)) D))) D) D) (E (P (P (S (State.search 3059 3840 29 3) chunk137) D) D) (E (P (P (P (P (P (P D D) D) (E (J 35 (P (P D D) (E (J 14095 D) D))) D)) (E (J 39 (P D (E (J 2045 D) D))) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 125 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 37 (P (P (P D (E (J 341 D) D)) (E (J 547 D) D)) D)) D)) (E (J 41 (P D (E (J 1283 D) D))) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk138 : (State.power 7 8 19 1 4).Closed :=
  checkCertificate_sound cert_chunk138 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk139 : Certificate := (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 51 (P D (E D D))) D)) D) D)) (E (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) (E (J 73 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 137 D) D)) D) (E (J 213 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P D D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk139 : (State.search 119 144 29 4).Closed :=
  checkCertificate_sound cert_chunk139 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk140 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk140 : (State.search 2737 3456 33 3).Closed :=
  checkCertificate_sound cert_chunk140 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk141 : Certificate := (E (P (P (P (P (S (State.search 2737 3456 33 3) chunk140) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 613 D) D)) D)) (E (J 45 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 233 D) D)) (E (J 269 D) D)) D) D) (E (J 543 D) D)) D) D)) (E (J 51 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 47 D) D)) (E (J 51 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk141 : (State.power 119 144 23 1 3).Closed :=
  checkCertificate_sound cert_chunk141 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk142 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 603 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk142 : (State.search 2261 2880 43 3).Closed :=
  checkCertificate_sound cert_chunk142 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk143 : Certificate := (P (P (P (P (P (S (State.search 2261 2880 43 3) chunk142) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) (E (J 209 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 1825 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 237 D) D)) D) D) (E (J 361 D) D)) (E (J 449 D) D)) D) D) (E (J 2953 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk143 : (State.search 2261 2880 33 3).Closed :=
  checkCertificate_sound cert_chunk143 _ (by decide +kernel)

end OddCofactor15
