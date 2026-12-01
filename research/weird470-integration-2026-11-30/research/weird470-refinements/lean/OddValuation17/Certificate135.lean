import OddValuation17.Certificate134

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1080 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 66785 86868 77 3) chunk1079) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 425 D) D)) D) (E (J 491 D) D)) (E (J 537 D) D)) D) (E (J 665 D) D)) (E (J 761 D) D)) D) (E (J 1099 D) D)) D) D) D)) D)) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 507 D) D)) D) (E (J 605 D) D)) (E (J 675 D) D)) D) (E (J 891 D) D)) (E (J 1073 D) D)) D) (E (J 1893 D) D)) D) D)) D)) D) (E (J 99 (P (P (P (P (P (P (P (P (P D D) D) (E (J 873 D) D)) D) (E (J 1215 D) D)) (E (J 1529 D) D)) D) (E (J 3403 D) D)) (E (J 9663 D) D))) D)) D) D) (E (J 117 (P (P D D) D)) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 267 D) D)) D) (E (J 559 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1080 : (State.search 66785 86868 43 3).Closed :=
  checkCertificate_sound cert_chunk1080 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1081 : Certificate := (P (P (P (P (P (P (S (State.search 1805 2286 43 4) chunk1076) (E (P (P (P (P (P (P (P (P (P (S (State.search 74005 96012 61 3) chunk1078) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 579 D) D)) D) (E (J 713 D) D)) (E (J 811 D) D)) D) (E (J 1145 D) D)) (E (J 1465 D) D)) D) (E (J 3597 D) D)) D)) D)) D) D) (E (J 115 (P (P (P (P D D) D) D) D)) D)) D) D) (E (J 157 D) D)) D) (E (J 229 D) D)) D)) D) (E (J 39 (P (S (State.search 66785 86868 43 3) chunk1080) (E (J 1483 D) D))) (E (J 41 D) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 1115 D) D)) (E (J 1377 D) D)) D) D)) (E (P (P (P (P D (E (J 1417 D) D)) (E (J 1867 D) D)) D) (E (J 5675 D) D)) D)) D) (E (J 105 (P (P (P D D) (E (J 3317 D) D)) (E (J 7603 D) D))) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 173 D) D)) D) (E (J 203 D) D)) D) D) (E (J 291 D) D)) (E (J 345 D) D)) D) D) (E (J 1001 D) D)) D)) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1081 : (State.search 1805 2286 31 4).Closed :=
  checkCertificate_sound cert_chunk1081 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1082 : Certificate := (E (P (P (P (P (P (S (State.search 1805 2286 31 4) chunk1081) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 281 D) D)) D) (E (J 365 D) D)) D) D) (E (J 781 D) D)) (E (J 1367 D) D)) D)) (E (J 59 D) D))) D) D) (E (J 111 (P D (E (J 14521 D) D))) (E (J 139 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 235 D) D)) D)) D) (E (J 39 (P (P (P (P D (E (J 277 D) D)) D) (E (J 607 D) D)) (E (J 1867 D) D))) D)) D) D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 113 D) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1082 : (State.power 5 6 19 2 4).Closed :=
  checkCertificate_sound cert_chunk1082 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1083 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1083 : (State.search 85 108 67 4).Closed :=
  checkCertificate_sound cert_chunk1083 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1084 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1084 : (State.search 5185 6696 71 3).Closed :=
  checkCertificate_sound cert_chunk1084 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1085 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 99 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1085 : (State.search 5015 6480 71 3).Closed :=
  checkCertificate_sound cert_chunk1085 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1086 : Certificate := (P (P (P (P (P (S (State.search 5015 6480 71 3) chunk1085) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 249 D) D)) D) D) (E (J 335 D) D)) (E (J 385 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 317 D) D)) D) (E (J 391 D) D)) D) D) (E (J 653 D) D)) (E (J 871 D) D)) D) (E (J 3131 D) (E (J 10007 D) D)))) (E (J 65 (P (P (P (P D (E (J 791 D) D)) (E (J 1131 D) D)) D) (E (J 18179 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1086 : (State.search 5015 6480 61 3).Closed :=
  checkCertificate_sound cert_chunk1086 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1087 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 105 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1087 : (State.search 4505 5832 79 3).Closed :=
  checkCertificate_sound cert_chunk1087 _ (by decide +kernel)

end OddValuation17
