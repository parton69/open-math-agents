import OddValuation17.Certificate111

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk896 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk896 : (State.search 149891 192000 53 3).Closed :=
  checkCertificate_sound cert_chunk896 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk897 : Certificate := (P (P (P (P (P (P (S (State.search 149891 192000 53 3) chunk896) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 237 D) D)) D) D) (E (J 359 D) D)) (E (J 447 D) D)) D) D) (E (J 2861 D) D))) D)) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 285 D) D)) (E (J 321 D) D)) D) (E (J 437 D) D)) D) D) (E (J 1183 D) D)) (E (J 3351 D) D))) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 417 D) D)) (E (J 497 D) D)) D) (E (J 845 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk897 : (State.search 149891 192000 41 3).Closed :=
  checkCertificate_sound cert_chunk897 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk898 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 111 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 202027 256000 37 3) chunk893) D) D) D)) (E (S (State.search 188993 240000 31 3) chunk895) (E (P D (E (J 61 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (S (State.search 149891 192000 41 3) chunk897) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) (E (J 241 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 443 D) D)) D) D) (E (J 689 D) D)) D) (E (J 1179 D) D)) D) D)) D)) D) D) (E (J 119 D) (E (J 135 D) D))) (E (J 159 D) (E (J 197 D) D))) D) D) (E (J 25 (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 227 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk898 : (State.search 6517 8000 23 4).Closed :=
  checkCertificate_sound cert_chunk898 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk899 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 165 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 (P D (E D D))) D)) D) D) (E (J 135 D) D)) D) D) (E (J 201 D) D)) D) (E (J 329 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk899 : (State.search 215747 273600 41 3).Closed :=
  checkCertificate_sound cert_chunk899 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk900 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1001 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk900 : (State.search 180761 230400 43 3).Closed :=
  checkCertificate_sound cert_chunk900 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk901 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) D)) D)) D) (E (P (S (State.search 215747 273600 41 3) chunk899) D) D)) D) D) (E (P (P (P (P (P (S (State.search 180761 230400 43 3) chunk900) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 163 D) D)) D) D) (E (J 213 D) D)) (E (J 241 D) D)) D) D) (E (J 443 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 473 D) D)) (E (J 639 D) D)) D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk901 : (State.search 5831 7200 31 4).Closed :=
  checkCertificate_sound cert_chunk901 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk902 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk902 : (State.search 169099 216000 47 3).Closed :=
  checkCertificate_sound cert_chunk902 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk903 : Certificate := (P (P (P (P (P (S (State.search 169099 216000 47 3) chunk902) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 125 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) (E (J 275 D) D)) (E (J 323 D) D)) D) D) (E (J 829 D) D)) D)) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 207 D) D)) D) (E (J 251 D) D)) D) D) (E (J 395 D) D)) (E (J 503 D) D)) D) D) (E (J 10169 D) D))) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 447 D) D)) D) (E (J 711 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk903 : (State.search 169099 216000 37 3).Closed :=
  checkCertificate_sound cert_chunk903 _ (by decide +kernel)

end OddValuation17
