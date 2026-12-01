import OddValuation17.Certificate038

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk312 : Certificate := (E (P (P (S (State.search 1025 1302 47 3) chunk311) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 87 D) D))) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 147 D) (E (J 155 D) D))) D) D) (E (J 225 D) (E (J 251 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 159 D) D)) D) D) (E (J 255 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) (E (J 259 D) D)) D) (E (P D D) D))) (E (P D (E (P D D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk312 : (State.power 25 31 41 1 3).Closed :=
  checkCertificate_sound cert_chunk312 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk313 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (J 69 D) D)) D) D) D))) (E (P (P (P (P D (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 81 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 99 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 89 D) (E (J 89 D) D))) (E (J 91 D) (E (J 93 D) D))) D) (E (J 99 D) (E (J 101 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) (E (J 123 D) (E (J 129 D) D))) D) D) (E (J 161 D) (E (J 171 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk313 : (State.search 925 1178 47 3).Closed :=
  checkCertificate_sound cert_chunk313 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk314 : Certificate := (P (P (S (State.search 925 1178 47 3) chunk313) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 97 D) D))) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 111 D) (E (J 115 D) D))) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 149 D) (E (J 157 D) D))) (E (J 163 D) (E (J 171 D) D))) D) D) (E (J 237 D) (E (J 257 D) D))) D) D) (E (J 537 D) (E (J 705 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 751 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk314 : (State.search 925 1178 43 3).Closed :=
  checkCertificate_sound cert_chunk314 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk315 : Certificate := (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 121 D) (E (J 125 D) D))) (E (J 127 D) (E (J 131 D) D))) D) (E (J 143 D) (E (J 147 D) D))) D) D) (E (J 179 D) (E (J 189 D) D))) (E (J 199 D) (E (J 211 D) D))) D) D) (E (J 321 D) (E (J 361 D) D))) D) D) (E (J 1331 D) (E (J 3243 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 201 D) D)) (E (J 225 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 5849 D) D))) (E (J 45 (P D (E (J 6377 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk315 : (State.power 925 1178 41 1 2).Closed :=
  checkCertificate_sound cert_chunk315 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk316 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 97 (P D D)) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) D) (E (J 183 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 167 D) D)) (E (J 185 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 871 D) D)) D) (E (J 45 (P D (E (J 1613 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk316 : (State.search 34225 43617 43 3).Closed :=
  checkCertificate_sound cert_chunk316 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk317 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D))) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) D))) D) (S (State.power 25 31 43 1 3) chunk310)) (S (State.power 25 31 41 1 3) chunk312)) D) (E (P (P (S (State.search 925 1178 43 3) chunk314) (S (State.power 925 1178 41 1 2) chunk315)) D) (E (P (P (S (State.search 34225 43617 43 3) chunk316) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 207 D) D)) (E (J 233 D) D)) D) D) (E (J 415 D) D)) D) D) (E (J 24685 D) D))) (E (J 47 (P D D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 885 D) D)) D) D)) (E (J 45 (P (P (P D D) D) (E (J 46949 D) D))) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk317 : (State.search 25 31 37 4).Closed :=
  checkCertificate_sound cert_chunk317 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk318 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (J 75 D) (E (J 77 D) D))) (E (P D (E (J 77 D) D)) D))) D) (E (P (P (P (P D D) (E (J 81 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) (E (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 95 D) D))) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (J 129 D) (E (J 133 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk318 : (State.search 775 992 59 3).Closed :=
  checkCertificate_sound cert_chunk318 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk319 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) (E (J 105 D) D))) D) D) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) (E (J 161 D) (E (J 167 D) D))) (E (J 173 D) (E (J 179 D) D))) D) (E (J 201 D) (E (J 211 D) D))) D) D) (E (J 285 D) (E (J 307 D) D))) (E (J 337 D) (E (J 373 D) D))) D) D) (E (J 929 D) (E (J 1375 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) (E (J 397 D) D)) D) D) (E (J 1579 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk319 : (State.power 775 992 47 1 2).Closed :=
  checkCertificate_sound cert_chunk319 _ (by decide +kernel)

end OddValuation17
